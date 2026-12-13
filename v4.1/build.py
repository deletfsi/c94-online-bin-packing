"""Compile the complete v4 + v4.1 source graph with Lean in a fresh directory."""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
BASE = HERE.parent / "v4"
V4 = BASE / "formal"
REVIEWS = ("Audit", "Review", "Audit41")
FORBIDDEN = re.compile(r"(?<!\w)(sorry|admit|axiom|native_decide|implemented_by|unsafe|ofReduceBool)(?!\w)")


def sources():
    modules = {}
    for root in (V4, V4 / "C94", V4 / "endpoint", HERE / "formal"):
        for path in sorted(root.glob("*.lean")):
            name = ("C94." if root == V4 / "C94" else "") + path.stem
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
    print((logs / "Audit41.txt").read_text())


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
            ready = sorted(name for name in pending if deps[name] <= done)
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
        print("PASS. Rebuilt v4 and v4.1 and checked all three declaration audits.")
