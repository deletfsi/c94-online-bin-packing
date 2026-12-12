"""Reprice eight scenarios and move one redundant partition point."""

from fractions import Fraction as F
from pathlib import Path
import shutil

d = Path("edges")
shutil.copytree(Path(__file__).resolve().parents[2] / "baseline", d)
rows = [x.split() for x in (d / "duals").read_text().splitlines()]
for index in (1564, 1568, 1623, 1625, 1628, 1643, 1657, 1658):
    rows[index][-1] = str(F(rows[index][-1]) - F(1, 2500000))
rows[2199][1] = rows[2200][1]
del rows[2200]
old = rows[1855]
high = old[1]
edge = str(F(1, 3) + F(1, 38400))
old[1] = edge
rows.insert(1856, [edge, high] + rows[1856][2:])
(d / "duals").write_text("".join(" ".join(x) + "\n" for x in rows))
