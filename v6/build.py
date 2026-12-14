"""Compile the complete V6 source graph with Lean in a fresh directory."""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
BASE = HERE
FORMAL = BASE / "formal"
REVIEWS = ("Audit", "Review", "WUCheck", "Results6", "Complete")
FORBIDDEN = re.compile(r"(?<!\w)(sorry|admit|axiom|native_decide|implemented_by|unsafe|ofReduceBool)(?!\w)")


def sources():
    modules = {}
    for root in (FORMAL, FORMAL / "C94", FORMAL / "endpoint"):
        for path in sorted(root.glob("*.lean")):
            name = ("C94." if root == FORMAL / "C94" else "") + path.stem
            if name in modules:
                raise ValueError(f"Duplicate module {name}")
            modules[name] = path
    return modules


def graph(modules):
    deps = {}
    for name, path in modules.items():
        code = path.read_text(encoding="utf-8")
        match = FORBIDDEN.search(code)
        if match:
            raise ValueError(f"{path.name} contains {match.group()}")
        imports = re.findall(r"^(?:public |meta )*import ([.\w]+)", code, re.M)
        deps[name] = {m for m in imports if m in modules}
        for m in imports:
            if m not in modules and m != "Init" and not m.startswith("Mathlib."):
                raise ValueError(f"Missing project module {m}")
    visited = set()
    queue = list(REVIEWS)
    while queue:
        name = queue.pop()
        if name not in visited:
            visited.add(name)
            queue.extend(deps[name])
    if set(modules) != visited:
        raise ValueError(f"Unreviewed modules: {sorted(set(modules) - visited)}")
    return deps


def relative(name):
    return Path(name.replace(".", "/") + ".lean")


def build_one(name, src, out, logs, env):
    path = relative(name)
    dest = out / path.with_suffix(".olean")
    command = ["lean", "-DautoImplicit=false", "-o", str(dest), str(path)]
    with (logs / (name + ".txt")).open("wb") as log:
        result = subprocess.run(command, cwd=src, env=env, stdout=log, stderr=subprocess.STDOUT)
    if result.returncode:
        print((logs / (name + ".txt")).read_text(), file=sys.stderr)
        raise RuntimeError(f"Lean failed on {name} ({result.returncode})")


def audit(src, logs):
    for name in REVIEWS:
        subprocess.run([sys.executable, str(BASE / "audit.py"), name + ".lean",
                        str(logs / (name + ".txt"))], cwd=src, check=True)
    for name in REVIEWS[2:]:
        print((logs / (name + ".txt")).read_text())


def build(modules, deps, work, jobs):
    src, out, logs = (work / d for d in ("source", "out", "log"))
    for d in (src / "C94", out / "C94", logs):
        d.mkdir(parents=True)
    for name, path in modules.items():
        shutil.copyfile(path, src / relative(name))
    env = os.environ.copy()
    env["LEAN_PATH"] = str(out) + os.pathsep + env["LEAN_PATH"]
    env.setdefault("LEAN_NUM_THREADS", "1")
    pending, done, running = set(deps), set(), {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while pending or running:
            ready = sorted((name for name in pending if deps[name] <= done), key=lambda n: (n not in ("C94.Part77", "K99","Chart","C94.Branch","C94.EvalSound","Fast"),n))
            for name in ready[:jobs-len(running)]:
                future = pool.submit(build_one, name, src, out, logs, env)
                running[future] = name
                pending.remove(name)
            if not running:
                raise RuntimeError("Import cycle")
            for future in wait(running, return_when=FIRST_COMPLETED).done:
                name = running.pop(future)
                future.result()
                done.add(name)
                print(f"[{len(done)}/{len(modules)}] {name}", flush=True)
    audit(src, logs)
    if os.getenv("CONTROL") == "1":
        subprocess.run([sys.executable, str(HERE / "negative.py")],env=env,check=True)
    if os.getenv("REPLAY") == "1":
        for name in ("Audit","Review","Finish","WUCheck","SharpTransfer","SharpAccounting","PoolGeometry","BinLift","Cycle","Stream","Bank","Guards","Classes","Margin","Pairs","Discount","Floor","Knock","Six","Lower6","Orders","Blocked","LowerG","Upgrade","NestPrice","NestMachine","NestGain","NestRank","NestBound","NestOrder","NestFail","LowerH","Results6","Frontier","Necessary","Complete"):
            subprocess.run(["leanchecker","-v",name],cwd=out,env=env,check=True)
    if os.getenv("FRESH") == "1":
        subprocess.run(["leanchecker","-v","--fresh","Complete"],cwd=out,env=env,check=True)


if __name__ == "__main__":
    modules = sources()
    deps = graph(modules)
    if sys.argv[1:] == ["--plan"]:
        print(f"{len(deps)} source modules, import graph only. No Lean proof run.")
    elif sys.argv[1:]:
        raise SystemExit("Use check_lean.sh for the full build.")
    else:
        with TemporaryDirectory(prefix="c94-wu-") as tmp:
            build(modules, deps, Path(tmp).resolve(), max(1, int(os.getenv("JOBS", "2"))))
        print("PASS. Rebuilt V6 and checked all five declaration audits.")
