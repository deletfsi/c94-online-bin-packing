#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONNOUSERSITE=1 PYTHONDONTWRITEBYTECODE=1
unset NO_TIME CORRUPT VERIFY_HISTORICAL PYTHONOPTIMIZE
export V4_REQUIRED=1
mkdir -p results
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
date -u '+start %FT%TZ'
python3 verify/pack_test.py
python3 verify/priority_example.py
python3 formal/gen_table.py
python3 formal/gen_rows.py
gcc -O3 -std=c11 verify/timegmp.c -lgmp -o "$tmp/check"
python3 verify/peak.py
R=$(python3 verify/peak.py --coefficient)
args=(certificate/bounds certificate/proportions certificate/duals "$R" certificate/bands 63/50)
python3 -u verify/direct.py "$R" "$tmp/python.trace" > "$tmp/python.log" 2>&1 &
pid=$!
"$tmp/check" "${args[@]}" > "$tmp/gmp.trace"
if ! wait "$pid"; then cat "$tmp/python.log"; exit 1; fi
cat "$tmp/python.log"
[ "$(wc -l < "$tmp/gmp.trace")" -eq 3000 ]
cmp "$tmp/python.trace" "$tmp/gmp.trace"
cmp "$tmp/python.trace" results/rows.trace
sha256sum results/rows.trace
for flag in CORRUPT NO_TIME; do
  if env "$flag=1" "$tmp/check" "${args[@]}" > /dev/null 2>"$tmp/bad"; then exit 1; fi
  echo "$flag"
  grep '^FAIL row ' "$tmp/bad"
  if [[ "$flag" = NO_TIME ]]; then grep -q '^FAIL row 1342 ' "$tmp/bad"; else grep -q '^FAIL row 0 ' "$tmp/bad"; fi
done
date -u '+end %FT%TZ'
echo 'PASS exact pricing and negative controls'
