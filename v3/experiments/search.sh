#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
base=$(cd "$src/../../v2" && pwd)
solver="$base/experiments/design"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
export PYTHONDONTWRITEBYTECODE=1 PYTHONPATH="$solver" OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
unset PYTHONOPTIMIZE
g++ -O3 -std=c++17 -fPIC -shared "$solver/scan.cpp" -o scan.so
FROM="$base/certificate" python3 "$src/refine.py" refined 1855:8 1856:4 1857:2 1858:2 1859:3
FROM=refined python3 "$solver/fit.py" 1.570390 phase1 45 360 70000 360
FROM=phase1 python3 "$solver/fit.py" 1.570389 phase2 55 300 150000 300
FROM=phase2 python3 "$solver/lift.py" final 1.57038988
diff -rq "$src/../certificate" final
echo 'Reproduced all eight files from the v2 table.'
