#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset VERIFY_HISTORICAL HISTORICAL_ONLY PYTHONOPTIMIZE VERIFY_FIRST VERIFY_NATURAL_LOWER VERIFY_TRACE VERIFY_LOWER C94_WITNESS
export PYTHONDONTWRITEBYTECODE=1 V4_REQUIRED=1
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 rebuild.py "$tmp/new"
python3 formal/scripts/verify_data.py
flags=(-lgmp)
if command -v pkg-config >/dev/null && pkg-config --exists gmp; then
    read -r -a flags <<<"$(pkg-config --cflags --libs gmp)"
fi
cc -O3 -std=c11 -Wall -Wextra verify/v4.c "${flags[@]}" -o "$tmp/v4"
check_table(){
    local d=$1 expected=$2 trace=$3 r
    r=$(awk 'NR==1{print $4}' "results/$expected.txt")
    echo "C/GMP for $expected"
    VERIFY_TRACE="$tmp/c.trace" "$tmp/v4" "$d/bounds" "$d/proportions" "$d/duals" "$r" "$d/bands" > "$tmp/c.out"
    cmp "$tmp/c.out" "results/$expected.txt"
    cmp "$tmp/c.trace" "results/$trace.trace"
    cat "$tmp/c.out"
    echo "Python Fraction for $expected"
    VERIFY_TRACE="$tmp/p.trace" python3 verify/exact.py "$d/bounds" "$d/proportions" "$d/duals" "$r" --bands "$d/bands" > "$tmp/p.out"
    cmp "$tmp/c.out" "$tmp/p.out"
    cmp "$tmp/c.trace" "$tmp/p.trace"
    echo "All 3000 row bounds and the two summaries agree exactly."
}
case "${1:-}" in
    --both) export CLAIM_C=8778; check_table baseline previous previous ;;
    "") ;;
    *) echo "Usage: bash replay.sh [--both]" >&2; exit 2 ;;
esac
export CLAIM_C=8779
C94_WITNESS=$(cat experiments/witness.txt)
export C94_WITNESS
check_table "$tmp/new" maximum upper
python3 experiments/peaks.py
