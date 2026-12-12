"""Audit the modifications, an attained pricing witness and the exact comparisons."""

from fractions import Fraction as F
from pathlib import Path
from decimal import Decimal, getcontext
import sys

root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root / "verify"))
from exact import read, model, weights, additive_bound

if not __debug__:
    raise RuntimeError("Enable assertions.")
getcontext().prec = 38


def ratrows(path):
    return [tuple(map(F, row)) for row in read(path)]


def load(folder, trace):
    p = root / folder
    m = model(p / "bounds", p / "proportions", p / "bands")
    rows = ratrows(p / "duals")
    bounds = ratrows(root / "results" / (trace + ".trace"))
    assert len(rows) == len(bounds) == 3000
    assert all(a[:2] == z[:2] for a, z in zip(rows, bounds))
    assert rows[0][0] == 0 and rows[-1][1] == F(1, 2)
    assert all(a[1] == z[0] for a, z in zip(rows, rows[1:]))
    assert set(m[2]) <= {x for x, y, *_ in rows} | {F(1, 2)}
    return m, rows, [z[-1] for z in bounds]


def dec(x):
    return Decimal(x.numerator) / x.denominator


m0, old, pre = load("baseline", "previous")
m, rows, post = load("certificate", "upper")
assert m0[0] == m[0] and m0[4] == m[4]
assert additive_bound(m0, 15) == 8778 and additive_bound(m, 15) == 8779
assert m[3] == F(162000000000000007, 254403979469837190) > m0[3]
changed = [j for j in m[1] if m[1][j] != m0[1][j]]
assert len(changed) == 390 and sum(j <= 342 for j in changed) == 85 and 984 in changed
assert [j for j in changed if set(m[1][j]) != set(m0[1][j])] == [511]
assert set(m[1][511]) == {1, 2, 4}
assert set(m[2]) - set(m0[2]) == {F(401, 1000)}
assert set(m0[2]) <= set(m[2])
xs = {r[0] for r in rows}
xs0 = {r[0] for r in old}
assert xs - xs0 == {F(4267, 12800)} and xs0 - xs == {F(8, 21)}
P = F((root / "experiments/witness.txt").read_text().strip())
for t in (1639, 1640):
    rho, unit, _ = weights(m, *rows[t])
    paid, room = F(0), F(1)
    for j, n in [(1, 1), (250, 1), (885, 1), (896, 3), (929, 4), (932, 19), (963, 3)]:
        size, w = unit[j - 1]
        assert size == m[0][j]
        room -= n * size
        paid += n * w
    assert room == F(43, 7527643200)
    assert paid + room * rho == post[t] == P
assert P == max(post) == F((root / "results/maximum.txt").read_text().split()[3])
assert all(post[t] == P for t in range(1629, 1656))
assert max(pre) == F((root / "results/previous.txt").read_text().split()[3])
R = F(157039494, 100000000)
assert F("1.57") < P < R < max(pre) < F("1.570399837926")
print("Tiny fill", m[3])
print("Exact pricing maximum", dec(P))
print("Coefficient used in Lean", dec(R))
print("R minus pricing maximum", dec(R - P))
print("Decrease from v1 exact coefficient", dec(max(pre) - R))
print(
    "Two attaining patterns verified. The 27 witness-clipped entries are upper bounds."
)
