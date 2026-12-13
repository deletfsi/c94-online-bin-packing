"""Exploratory separation of whole-bin and residual-capacity constraints.
Approximate prices from this module are never used as proof obligations.
"""

from pathlib import Path
import sys, time, ctypes as ct, os, math
import numpy as np
from fractions import Fraction as F
from bisect import bisect_left

root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root / "verify"))
from exact import model, read


def load(folder):
    table = model(folder / "bounds", folder / "proportions", folder / "bands")
    rows = [tuple(map(F, r)) for r in read(folder / "duals")]
    return table, rows


base = Path(os.environ["FROM"])
m, rows = load(base)
b, p, cuts, B, res = m
M = 984
T = len(rows)
P = 998
G = 10**27


def grid(x):
    return -(-x * G // 1)


def convert(a):
    return np.array([(grid(x) % (2**64), grid(x) >> 64) for x in a], dtype="uint64")


bs = convert(b)
k = np.array([bisect_left(m.neg_boundaries, -x) for x, y, *_ in rows], dtype="i")
anchor = [m.anchor(x, y) or (0, F(0)) for x, y, *_ in rows]
ai = np.array([j for j, g in anchor], dtype="i")
aux = convert(z for (x, y, *_), (_, g) in zip(rows, anchor) for z in [x, y, g])
f = np.array([float(m.factor(x, y)) for x, y, *_ in rows])
X, Y, U, V, W = np.array(rows, dtype="d").T.copy()
beta = np.array([float(g - b[j]) if j else 0 for j, g in anchor])
types = [(j, i) for j in range(2, 985) for i in p[j]]
ids = {u: q for q, u in enumerate(types)}
N = len(types)
first = np.r_[0, np.cumsum([len(p[j]) for j in range(2, 985)])]
indices = lambda j: range(first[j - 2], first[j - 1])
vols = [res[i] if j == M else b[j - 1] * i for j, i in types]
norm = {j: (B if j == M else sum(i * v for i, v in p[j].items())) for j in p}
z0 = np.array([float(p[j][i] / norm[j]) for j, i in types])
ref = np.array([float(b[j]) if j < M else 1.0 for j, i in types])
high = np.array([v > F(1, 2) for v in vols])
start = np.array([float(min(v, 1 - v)) for v in vols])
wb = np.where(high, 0, 1).astype("d")
changes = X[:, None] >= start[None, :]
slope = (high[None, :] - changes.astype("b")).astype("b")


def charge(t, l, w):
    return (1 if (not high[l] or changes[t, l]) else 0) + int(slope[t, l]) * w


S = np.array([float(x) for x in b] + [0.0] * 14)
ti = np.nonzero(ai)[0]
aj = ai[ti]
al = np.array([ids[j, 2] for j in aj])
li = np.nonzero(k <= 342)[0]


exec(Path(__file__).resolve().with_name("law.py").read_text())

def evalW(z=z0, w=W, u=U, v=V):
    out = np.empty((T, P))
    c = np.where(slope == 1, 0.0, 1.0) + slope * w[:, None]
    out[:, 2:985] = np.add.reduceat(c * z[None, :], first[:-1], axis=1)
    out[:, 0] = 0
    out[:, 1] = w
    out[:, 985] = u
    out[:, 986] = v
    adj = beta[ti] * (1.0 - w[ti])
    out[ti, aj] -= adj * z[al]
    out[ti, 987] = out[ti, aj] + adj
    modify(out,z,w,u,v)
    return out, np.ascontiguousarray(out[:, 984] * f)


lib = ct.CDLL("./scan.so").all
lib.argtypes = (
    [ct.c_int, ct.c_int, ct.c_double]
    + [ct.c_void_p] * 7
    + [ct.c_double]
    + [ct.c_void_p] * 3
)
lib.restype = None


def price(z=z0, w=W, u=U, v=V, threshold=0, maxvis=10000):
    out, rho = evalW(z, w, u, v)
    paths = np.zeros((2 * T, P), dtype="i")
    obs = np.zeros(2 * T)
    vis = np.zeros(2 * T, dtype="i")
    ptr = lambda *arrays: [ar.ctypes.data for ar in arrays]
    lib(
        T,
        maxvis,
        G,
        *ptr(bs, aux, k, ai, out, rho, Y),
        threshold,
        *ptr(obs, paths, vis)
    )
    return obs, paths, vis
