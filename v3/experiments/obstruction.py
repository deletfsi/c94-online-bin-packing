"""Derive the conservative coefficients of the separate two-row Lean lemma.
The only fixed quota vectors needed are v2 classes 511, 612, 719 and 853.
"""
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")
base = Path(__file__).resolve().parents[2] / "v2" / "certificate"
b = {int(j): F(x) for j, x in (line.split() for line in (base / "bounds").read_text().splitlines())}
p = defaultdict(dict)
for line in (base / "proportions").read_text().splitlines():
    j, i, q = line.split()
    p[int(j)][int(i)] = F(q)

third, half = F(1, 3), F(1, 2)
last = F(629, 1260)
assert b[342] == third and b[2] <= last < half
A = [511, 612, 853]
B = [612, 719]
C = [612] + [853] * 5
assert third - sum(b[j] for j in A) == F(1, 14520)
assert half - third - sum(b[j] for j in B) == F(1, 960)
assert half - third - sum(b[j] for j in C) == F(1, 2904)

def cost(items, x, w):
    total = F(0)
    for j in items:
        assert sum(p[j].values()) == 1
        mu = sum(i * q for i, q in p[j].items())
        for i, q in p[j].items():
            cap = i * b[j - 1]
            if cap > half:
                charge = 1 if cap >= 1 - x else w
            else:
                charge = 1 - w if cap <= x else 1
            total += q * charge / mu
    return total

# Affinity in w makes the two endpoint comparisons sufficient.
scale = 10**10
for w in [0, 1]:
    assert cost(A, third, w) * scale >= 5233568244 - 1360035224 * w
    assert (w + cost(B, third, w)) * scale >= 2600940672 + 9325905907 * w
    assert cost(C, last, w) * scale >= 1439292846
    assert 2*b[341] >= 1-last
print("Checked strict capacities and all six endpoint inequalities from four v2 classes.")
R = F(157002, 100000)
z = R - 1 - F(1439292846, scale)
v0 = 1 - z / (1-z) * (R-1)
lower = (2 * v0 + F(5233568244, scale) - R) / F(1360035224, scale)
upper = (R - v0 - F(2600940672, scale)) / F(9325905907, scale)
assert lower > F(7862, 10000) > upper
print("Incompatible necessary bounds at 1.57002:", "w >=", lower, "and w <=", upper)

