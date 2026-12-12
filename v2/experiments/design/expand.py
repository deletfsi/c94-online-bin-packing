"""Add a permitted positive share while retaining coverage of events."""

from oracle import *
import shutil

dest = Path(sys.argv[1])
shutil.copytree(base, dest, dirs_exist_ok=True)
for data in sys.argv[2:]:
    j, i = map(int, data.split(":"))
    assert i not in p[j]
    v = i * b[j - 1]
    assert min(v, 1 - v) in {x for x, y, *_ in rows}
    q = F(1, 10**10)
    a = max(p[j], key=lambda i: p[j][i])
    p[j][a] -= q
    p[j][i] = q
(dest / "proportions").write_text(
    "".join(f"{j} {i} {q}\n" for j in p for i, q in sorted(p[j].items()))
)
