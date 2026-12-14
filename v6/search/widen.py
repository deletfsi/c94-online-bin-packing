"""Sequential linear programming with a changing set of bin patterns."""

from timecharge import *
if os.getenv("RHO"):
    f[-1]*=float(os.environ["RHO"])
import highspy as hp
from scipy.sparse import coo_matrix
from collections import defaultdict
import shutil

np.set_printoptions(precision=14, suppress=True)
# linear program solves for scaled deviations in q_i=a_i/mu from an exact starting table
scale = 1e6
j0 = 2
duals = 1
adjust_uv = 1
toll = 0.03
radius = int(sys.argv[4])
depth = int(sys.argv[5])
penalty_bound = int(sys.argv[6])
target = float(sys.argv[1])
name = sys.argv[2]
J = first[j0 - 2]
n = N + 3 * T
up = np.zeros(n)
lo = np.zeros(n)
up[J:N] = radius
lo[J:N] = np.maximum(-radius, (1.0e-10 - z0[J:N]) / ref[J:] * scale)
if duals:
    up[N : N + T] = np.minimum(radius, (1 - W) * scale)
    lo[N : N + T] = np.maximum(-radius, -W * scale)
    if adjust_uv:
        for g, m0 in [(N + T, U), (N + 2 * T, V)]:
            up[g + li] = np.minimum(radius, (1 - m0[li]) * scale)
            lo[g + li] = np.maximum(-radius, -m0[li] * scale)
    else:
        up[N + li] = lo[N + li] = 0
cost = np.r_[np.zeros(n), np.ones(N), toll * np.ones(T * 3)]
lp = hp.Highs()
for option, val in [
    ("output_flag", False),
    ("threads", 1),
    ("primal_feasibility_tolerance", 1.0e-8),
    ("dual_feasibility_tolerance", 1.0e-8),
    ("solver", "simplex"),
]:
    lp.setOptionValue(option, val)
lp.addVars(2 * n, np.r_[lo, np.zeros(n)], np.r_[up, penalty_bound * np.ones(n)])
lp.changeColsCost(2 * n, np.arange(2 * n, dtype="i"), cost)
rr = []
cc = []
vv = []
bl = []
bu = []
labels = []


def add(co, high, low=-np.inf, label=None):
    for col, a in co.items():
        if abs(a) > 1.0e-10:
            rr.append(len(bl))
            cc.append(col)
            vv.append(a)
    bl.append(low)
    bu.append(high)
    labels.append(label)


def submit():
    if not bl:
        return
    A = coo_matrix((vv, (rr, cc)), shape=(len(bl), 2 * n)).tocsr()
    lp.addRows(
        len(bl), np.array(bl), np.array(bu), len(A.data), A.indptr, A.indices, A.data
    )
    rr.clear()
    cc.clear()
    vv.clear()
    bl.clear()
    bu.clear()


for l in np.nonzero(up - lo > 1.0e-11)[0]:
    add({l: 1, l + n: -1}, 0)
    add({l: -1, l + n: -1}, 0)
for j in range(j0, M):
    add({q: ref[q] * types[q][1] for q in indices(j)}, 0, 0)
    if os.getenv("LOCALD") and j > 342 and sum(z0[q] for q in indices(j)) < 1.5703993 * S[j]:
        add(
            {q: 1 for q in indices(j)},
            (target - sum(z0[q] for q in indices(j)) / S[j]) * scale,
            label=("d", j),
        )
edges = [F(0)] + [F(x) for x in (base / "bands").read_text().splitlines()] + [b[-1]]
for a, h in zip(edges, edges[1:]):
    val = {
        q: -float(max(res[i] - h, a * (res[i] // h))) for i in p[M] for q in [ids[M, i]]
    }
    add(val, (-1 - sum(z0[q] * v for q, v in val.items())) * scale, label=("tiny", a))
add(
    {q: 1 for q in indices(M)},
    (target - sum(z0[q] for q in indices(M))) * scale,
    label=("sand",),
)
for t in ons:
    add({N+t:-1},(W[t]-gamma)*scale)
    add({N+t:1,N+T+t:-1,N+2*T+t:1},(1-rates.max()-W[t]+U[t]-V[t])*scale)
for t in li:
    if not adjust_uv and j0 > 342:
        break
    q = ids[k[t], 2]
    d = z0[q]
    du = N + T + t
    dv = N + 2 * T + t
    dw = N + t
    u = U[t]
    v = V[t]
    w = W[t]
    add({du: 1, dv: -1}, (v - u) * scale)
    add(
        {du: -1, dw: 2 * d - 1, q: (2 * w - 1) * ref[q]},
        (u + (1 - 2 * d) * w - 1 + d) * scale,
        label=("uu", t),
    )
    add(
        {du: -d, dv: d - 1, q: -(u - v + 1) * ref[q]},
        (d * u + (1 - d) * v - 1 + d) * scale,
        label=("vv", t),
    )
    add(
        {du: -2 * d, dv: 2 * d - 1, dw: d, q: -(-2 * v + 2 * u + 2 - w) * ref[q]},
        ((1 - 2 * d) * v + 2 * d * u + (1 - w) * d - 1 + d) * scale,
        label=("pp", t),
    )
submit()
B0, rho0 = evalW()


# Differentiate the selected pattern. Class probabilities and w vary
# together, so the linear program models only the first-order terms.
def coeff(t, j, g, co):
    if j >= 988:
        co[N + t]+=g
        return
    dweight(t,j,g,co)

    if j == 1:
        co[N + t] += g
        return
    if j in [985, 986]:
        co[N + T * (j - 984) + t] += g
        return
    hi = j == 987
    if hi:
        j = ai[t]
    for q in indices(j):
        co[q] += g * ref[q] * charge(t, q, W[t])
        co[N + t] += g * z0[q] * slope[t, q]
    if ai[t] == j:
        q = ids[j, 2]
        da = beta[t] * g
        co[q] -= da * (1 - W[t]) * ref[q]
        co[N + t] += da * (z0[q] - int(hi))


def cut(h, counts):
    t = h // 2
    size = Y[t] if h % 2 else 1.0
    total = h % 2
    co = defaultdict(float)
    for j in np.nonzero(counts)[0]:
        num = int(counts[j])
        sz = (
            S[j]
            if j < 984 or j >= 988
            else (S[k[t]] if j == 985 else X[t] if j == 986 else float(anchor[t][1]))
        )
        size -= num * sz
        total += B0[t, j] * num
        coeff(t, j, num, co)
    total += rho0[t] * size
    if size < -2.0e-14:
        raise ValueError(size)
    coeff(t, M, size * f[t], co)
    return co, (target - total) * scale


# Project back to the probability simplices and repair dual inequalities.
# The exact verifiers reject invalid price vectors and missed patterns.
def save(it, z, w, u, v):
    out = Path(name)
    out.mkdir(exist_ok=True)
    for file in base.iterdir():
        if file.name not in ["proportions", "duals"]:
            shutil.copyfile(file, out / file.name)
    new = {j: p[j].copy() for j in p}
    for j in range(j0, M + 1):
        if max(abs(z[q] - z0[q]) for q in indices(j)) < 1.0e-16:
            continue
        raw = {i: max(1, round(z[ids[j, i]] * 10**16)) for i in p[j]}
        new[j] = {i: F(x, sum(raw.values())) for i, x in raw.items()}
    (out / "proportions").write_text(
        "".join(f"{j} {i} {q}\n" for j in new for i, q in new[j].items())
    )

    def modified(q, x):
        return q if abs(float(q) - x) < 1.0e-16 else F(round(x * 10**14), 10**14)

    lines = []
    for t, (x, y, uu, vv, ww) in enumerate(rows):
        un = modified(uu, u[t])
        vn = modified(vv, v[t])
        wn = modified(ww, w[t])
        if k[t] <= 342:
            d = new[k[t]][2]
            un = max(un, (1 - wn * (1 - d)) / (1 + d))
            vn = max(vn, un, 1 - d * un)
            if d < 1:
                vn = max(vn, (1 - 2 * d * un - (1 - wn) * d) / (1 - d))
            else:
                un = max(un, wn / 2)
            if vn > 1:
                vn = F(1)
                un = max(un, wn / 2)
        lines.append(f"{x} {y} {un} {vn} {wn}\n")
    (out / "duals").write_text("".join(lines))


exec(Path(__file__).resolve().with_name("mult.py").read_text())
seen = set()
z, w, u, v = z0, W, U, V
best = 2
start0 = time.time()
for it in range(int(sys.argv[3])):
    obs, paths, vis = price(z, w, u, v, threshold=target - 5.0e-11, maxvis=depth)
    live = np.where(obs > target + 1e-13)[0]
    if it>0:
        basename=name;name+="last";save(it,z,w,u,v);name=basename
    if obs.max() < best:
        best = obs.max()
        save(it,z,w,u,v)
    added = 0
    winX[:]=rwin*sums(z,gr0)<=gamma*sums(z,gr1)
    for h,pp in [(h,paths[h]) for h in live]+list(more(z,w,u,v,target)):
        co, rhs = cut(h, pp)
        if on[h//2]:
            tmp=defaultdict(float)
            t=h//2
            bad=0
            for j in list(np.flatnonzero(pp[343:984])+343)+[984]:
                row=onidx[t];j1=j-343
                A,B=rwin[row,j1],gamma
                if not A:continue
                jj=slice(first[j-2]-st,first[j-1]-st)
                zinit=z0[indices(j)]
                x=A*gr0[row,jj]@zinit
                y=B*gr1[row,jj]@zinit
                zz=(x if winX[row,j1] else y) - min(x,y)
                if j==984:
                    left=Y[t] if h%2 else 1.
                    for j2 in np.flatnonzero(pp):
                        left-=pp[j2]*(S[j2] if j2<984 or j2>=988 else (S[k[t]] if j2==985 else X[t] if j2==986 else float(anchor[t][1])))
                    bad+=left*f[t]*zz
                else:bad+=pp[j]*zz
            rhs+=bad*scale
        key = (
            tuple(
                sorted(
                    (q, round(float(s), 13))
                    for q, s in co.items()
                    if abs(s) > 1.0e-14 and up[q] > lo[q]
                )
            ),
            round(float(rhs), 6),
        )
        if key in seen:
            continue
        seen.add(key)
        add(co, rhs, label=("price", int(h),[(int(j),int(pp[j])) for j in np.nonzero(pp)[0]]))
        added += 1
    print(
        f"{it:3} +{added} / {len(live)} seen {len(seen)} max {obs.max():.14f} t {obs.argmax()/2} cutoffs {(vis>=depth).sum()} dt {time.time()-start0:.2f}",
        flush=True,
    )
    if not added or it + 1 == int(sys.argv[3]):
        break
    submit()
    #keep
    lp.run()
    if lp.getModelStatus() != hp.HighsModelStatus.kOptimal:
        print("LP", lp.getModelStatus(), flush=True)
        if lp.getModelStatus() != hp.HighsModelStatus.kInfeasible:
            break
        ok, has, dual = lp.getDualRay()
        if has:
            for q in np.argsort(-abs(dual))[:80]:
                if abs(dual[q])>1.e-7: print(round(float(dual[q]/np.max(abs(dual))),5),labels[q])
            print(
                "barrier",
                [
                    (labels[q], round(float(dual[q]), 4))
                    for q in np.argsort(-abs(dual))[:15]
                    if abs(dual[q]) > 1.0e-8
                ],
            )
        break
    dz = np.array(lp.getSolution().col_value)[:n] / scale
    z = z0 + ref * dz[:N]
    w = W + dz[N : N + T]
    u = U + dz[N + T : N + 2 * T]
    v = V + dz[N + 2 * T :]
print("Best floating estimate", best)
