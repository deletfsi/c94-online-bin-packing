"""Replay the exact changes to v1 without running a floating-point solver."""

from fractions import Fraction as F
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent


def lines(file):
    return [line.split() for line in file.read_text().splitlines()]


def substitutions(file, count):
    data = lines(ROOT / "experiments" / file)
    cols = {int(k): values for k, *values in data}
    assert len(cols) == len(data) == count
    return cols


def rebuild(out):
    if not __debug__:
        raise RuntimeError("Enable assertions")
    src = ROOT / "baseline"
    out.mkdir(parents=True, exist_ok=False)
    for name in ("bounds", "reserves", "bands", "closure", "global-anchors"):
        (out / name).write_bytes((src / name).read_bytes())
    props = {}
    for j, i, q in lines(src / "proportions"):
        props.setdefault(int(j), {})[int(i)] = F(q)
    assert sorted(props[511]) == [1, 4]
    props[511][2] = F(0)
    for j, values in substitutions("ratios.txt", 390).items():
        types = sorted(props[j])
        a = list(map(int, values))
        assert min(a) > 0 and len(a) == len(types)
        props[j] = {i: F(n, sum(a)) for i, n in zip(types, a)}
    with (out / "proportions").open("w") as file:
        for j, p in props.items():
            for i, q in sorted(p.items()):
                print(j, i, q, file=file)

    rows = {(F(x), F(y)): (F(u), F(v), F(w)) for x, y, u, v, w in lines(src / "duals")}
    cuts = {x for x, y in rows} | {F(1, 2)}
    cuts.remove(F(8, 21))
    cuts.add(F(4267, 12800))
    cuts = sorted(cuts)
    assert len(cuts) == 3001
    prices = substitutions("prices.txt", 356)
    factors = substitutions("factors.txt", 92)
    previous = {(F(x), F(y)): F(q) for x, y, q in lines(src / "tiny-weights")}
    with (out / "duals").open("w") as d, (out / "tiny-weights").open("w") as w:
        for t, pair in enumerate(zip(cuts, cuts[1:])):
            triple = tuple(map(F, prices[t])) if t in prices else rows[pair]
            assert len(triple) == 3
            print(*pair, *triple, file=d)
            q = F(factors[t][0]) if t in factors else previous.get(pair, F(1))
            if q > 1:
                print(*pair, q, file=w)
    truth = ROOT / "certificate"
    assert sorted(f.name for f in truth.iterdir()) == sorted(
        f.name for f in out.iterdir()
    )
    for f in truth.iterdir():
        assert f.read_bytes() == (out / f.name).read_bytes(), f.name
    print("All eight v2 certificate files match byte for byte.")


if __name__ == "__main__":
    rebuild(Path(sys.argv[1]))
