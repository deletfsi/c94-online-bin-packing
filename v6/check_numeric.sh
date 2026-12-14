#!/usr/bin/env bash
# Exact cross-checks and twelve order experiments, independent of the Lean build.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE NO_TIME CORRUPT VERIFY_HISTORICAL
export V4_REQUIRED=1
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
sha256sum -c --quiet SHA256SUMS
python3 formal/gen_table.py
python3 formal/gen_rows.py
python3 -u check_data.py
python3 - "$tmp/last.lean" <<'PY'
import sys, split_last
from pathlib import Path
src=Path('formal/C94/Part77.lean')
dst=Path(sys.argv[1])
split_last.run(src,dst)
assert src.read_bytes()==dst.read_bytes()
PY
python3 -u obstruction.py >"$tmp/obstruction.log"
cmp "$tmp/obstruction.log" results/obstruction.log
python3 -u verify/temporal.py certificate 1569206000001/1000000000000 "$tmp/price.trace"
cmp "$tmp/price.trace" results/verified.trace
python3 search/cycles.py >"$tmp/cycles.log"
cmp "$tmp/cycles.log" results/cycles.log
python3 -u verify/prefix.py
python3 -u verify/demo.py >"$tmp/demo.csv"
cmp "$tmp/demo.csv" results/demo.csv
echo "PASS. Data, pricing thresholds, witness and twelve order comparisons agree."
