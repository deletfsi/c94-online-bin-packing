#!/usr/bin/env bash
# Optional floating-point discovery. Writes only to a new temporary directory.
set -euo pipefail
cd "$(dirname "$0")/.."
root=$PWD
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
g++ -std=c++17 -fPIC -shared -O3 search/diversify.cpp -o "$tmp/scan.so"
cp "$tmp/scan.so" "$tmp/grow.so"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
export PRICE="49/100:0.00882,29/60:0.01638,4773/10000:0.02394,47/100:0.03024,7/15:0.03402,11/24:0.050,9/20:0.062,69/160:0.088,41/100:0.115,753/2000:0.159"
export sa=1.26 RHO=1.00002
unset LOCALD mode gam notiny PYTHONOPTIMIZE
cd "$tmp"
export FROM="$root/search/start"
sweep() {
  local name="$1" goal="$2" radius="$3" steps="$4" i
  for ((i=1;i<=steps;i++));do
    python3 -u "$root/search/widen.py" "$goal" "$name$i" 55 "$radius" 300000 "$radius" > "$name$i.log"
    printf '%s step %s  ' "$name" "$i"
    tail -1 "$name$i.log"
    if [[ $i -lt $steps ]];then export FROM="$tmp/$name$i"last;fi
  done
}
sweep h 1.56921 7800 4
export FROM="$tmp/h4"
sweep m 1.569206 3050 6
for f in proportions duals;do
  cmp "$tmp/m6/$f" "$root/certificate/$f"
  sha256sum "m6/$f"
done
echo 'PASS. The heuristic reproduced the stored quotas and dual rows on this machine.'
