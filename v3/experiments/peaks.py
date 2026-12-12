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
    bounds = ratrows(root / trace)
    assert len(rows) == len(bounds) == 3000
    assert all(a[:2] == z[:2] for a, z in zip(rows, bounds))
    assert rows[0][0] == 0 and rows[-1][1] == F(1, 2)
    assert all(a[1] == z[0] for a, z in zip(rows, rows[1:]))
    assert set(m[2]) <= {x for x, y, *_ in rows} | {F(1, 2)}
    return m, rows, [z[-1] for z in bounds]


def dec(x):
    return Decimal(x.numerator) / x.denominator


m0, old, pre = load("../v2/certificate", "../v2/results/maximum.trace")
m, rows, post = load("certificate", "results/upper.trace")
assert m0[0] == m[0] and m0[4] == m[4] and m0[2] == m[2]
assert additive_bound(m0, 15) == additive_bound(m, 15) == 8779
assert m[3] == F(2429999999999999825, 3816045269995115214) > m0[3]
changed = [j for j in m[1] if m[1][j] != m0[1][j]]
assert len(changed) == 396 and sum(j <= 342 for j in changed) == 97 and 984 in changed
assert all(set(m[1][j]) == set(m0[1][j]) for j in m[1])
xs = {r[0] for r in rows}
xs0 = {r[0] for r in old}
assert len(xs - xs0) == len(xs0 - xs) == 14
assert len(m.tiny_factors) == 360
assert rows[1855][:2] == (F(1, 3), F(102401, 307200))
assert rows[2999][:2] == (F(629, 1260), F(1, 2))
P = F((root / "experiments/witness.txt").read_text())
S = F((root / "experiments/seed.txt").read_text())
rho, unit, gap = weights(m, *rows[2999])
for first, expected, residue in [(342, S, F(79, 42560)), (321, P, F(649, 851200))]:
    for cap, initial, menu in [(F(1, 2), F(1), gap), (F(1), F(0), unit)]:
        left, paid = cap, initial
        for j in (([1] if cap == 1 else []) + [first, 612, 733, 868]):
            [charge] = [h for s, h in menu if s == m[0][j]]
            left -= m[0][j]
            paid += charge
        assert left == residue > 0 and paid + rho * left == expected
assert max(post[:-1]) == S < P == post[2999]
assert all(x == S for x in post[1500:1800])
assert P == F((root / "results/maximum.txt").read_text().split()[3])
R, R2 = F("1.5703898"), F("1.57039494")
assert F("1.57") < S < P < R < max(pre) < R2
print("Exact pricing maximum", dec(P))
print("Margin between the two patterns", dec(P - S))
print("Coefficient used in Lean", dec(R))
print("Decrease from the v2 Lean bound", dec(R2 - R))
print("Only row 2999 attains the global maximum. The 300 seeded entries are upper bounds.")
