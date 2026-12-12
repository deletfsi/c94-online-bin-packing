"""Raise selected tiny multipliers toward a small-class density envelope."""

from oracle import *
import shutil

out = Path(sys.argv[1])
v, d0 = evalW()
Smax = (v[:, 343:984] / S[None, 343:984]).max(axis=1)
orig = f.copy()
# Allow an overestimate of sand to delete nonpositive surpluses
# in nearly flat light bins. Test both families before rounding.
use = (
    (Smax > d0 - 1.0e-12)
    & (Smax <= d0 + 3.0e-5)
    & (np.arange(T) < 1600)
    & (np.arange(T) >= 1022)
)
f[use] *= (Smax[use] + 1.0e-12) / d0[use]
target = float(sys.argv[2])
obs, pa, vs = price(threshold=target, maxvis=80000)
bad = obs.reshape(-1, 2).max(axis=1) > target
print("raw", use.sum(), (bad & use).sum(), obs.max(), obs.argmax() / 2)
print(
    "most affected",
    [
        (int(i), float(obs[2 * i : 2 * i + 2].max()))
        for i in np.nonzero(bad & use)[0][:12]
    ],
)
f[bad] = orig[bad]
for t in range(0, T, 100):
    sel = slice(t, t + 100)
    if use[sel].any():
        print(t, use[sel].sum(), bad[sel].sum())
shutil.copytree(base, out, dirs_exist_ok=True)
lines = []
for t, (x, y, *_) in enumerate(rows):
    q = F(math.ceil(f[t] * 10**14), 10**14) if f[t] != orig[t] else m.factor(x, y)
    if q > 1:
        lines.append(f"{x} {y} {q}\n")
(out / "tiny-weights").write_text("".join(lines))
