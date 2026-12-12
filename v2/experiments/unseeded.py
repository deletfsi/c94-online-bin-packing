"""Recompute the 27 entries with no incumbent, using the plain v1 pricing routine."""
from pathlib import Path
from fractions import Fraction as F
import sys

root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root.parent / "v1" / "verify"))
from exact import model, read, weights, price

if not __debug__:
    raise RuntimeError("Enable assertions.")
d = root / "certificate"
m = model(d / "bounds", d / "proportions", d / "bands")
rows = [tuple(map(F, r)) for r in read(d / "duals")]
plain = [tuple(map(F, r)) for r in read(root / "results/maximum.trace")]
bounded = [tuple(map(F, r)) for r in read(root / "results/upper.trace")]
assert len(rows) == len(plain) == len(bounded) == 3000
for i, row in enumerate(rows):
    assert row[:2] == plain[i][:2] == bounded[i][:2]
    if 1629 <= i <= 1655:
        rho, unit, gap = weights(m, *row)
        a = price(unit, F(1), rho)
        b = 1 + price(gap, row[1], rho, incumbent=a-1)
        assert max(a, b) == plain[i][2] <= bounded[i][2]
        print("Unseeded pricing verified", i, flush=True)
    else:
        assert plain[i] == bounded[i]
peak = max(r[2] for r in plain)
assert [i for i, r in enumerate(plain) if r[2] == peak] == [1639, 1640]
print("All 3,000 entries accounted for. Both maxima occur on rows 1639 and 1640.")
