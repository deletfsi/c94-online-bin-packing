#!/usr/bin/env bash
# Standalone independent implementation in C, plus direct Python midpoint tests.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONNOUSERSITE=1 PYTHONDONTWRITEBYTECODE=1 V4_REQUIRED=1
unset NO_TIME CORRUPT VERIFY_HISTORICAL PYTHONOPTIMIZE
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
gcc -O3 -std=c11 verify/timegmp.c -lgmp -o "$tmp/check"
R=1569206000001/1000000000000
args=(certificate/bounds certificate/proportions certificate/duals "$R" certificate/bands 1/50)
"$tmp/check" "${args[@]}" > "$tmp/gmp.trace"
test "$(wc -l < "$tmp/gmp.trace")" -eq 3000
for flag in CORRUPT NO_TIME; do
  if env "$flag=1" "$tmp/check" "${args[@]}" > /dev/null 2>"$tmp/bad"; then exit 1; fi
  echo "$flag"
  grep '^FAIL row ' "$tmp/bad"
  if [[ "$flag" = NO_TIME ]]; then grep -q '^FAIL row 1342 ' "$tmp/bad"; else grep -q '^FAIL row 0 ' "$tmp/bad"; fi
done
python3 -u verify/direct.py "$R" "$tmp/python.trace"
cmp "$tmp/python.trace" "$tmp/gmp.trace"
cmp "$tmp/python.trace" results/verified.trace
sha256sum results/verified.trace
echo 'PASS. 3000 rows match across Python and C/GMP. Both negative controls rejected.'
