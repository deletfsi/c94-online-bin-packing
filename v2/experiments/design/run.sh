#!/usr/bin/env bash
# Optional discovery replay. The rational reconstruction needs no solver.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
export PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
g++ -O3 -std=c++17 -fPIC -shared "$src/scan.cpp" -o scan.so
python3 "$src/initial.py"
# Each pass specifies the target, output folder, iteration count, change
# radius in scaled coordinates, approximate search limit and L1 slack cap.
FROM=edges python3 "$src/fit.py" 1.570398 phase1 31 100 20000 100
FROM=phase1 python3 "$src/fit.py" 1.57039796 phase2 26 100 20000 150
FROM=phase2 python3 "$src/expand.py" larger 511:2
FROM=larger python3 "$src/fit.py" 1.570395 phase3 48 100 20000 150
FROM=phase3 python3 "$src/fit.py" 1.57039499 phase4 10 100 20000 150
FROM=phase4 python3 "$src/lift.py" lifted 1.570394996
FROM=lifted python3 "$src/fit.py" 1.570394935 phase5 17 450 350000 450
FROM=phase5 python3 "$src/lift.py" candidate 1.570394990
diff -rq "$src/../../certificate" candidate
echo "The discovery run reproduced the certificate."
