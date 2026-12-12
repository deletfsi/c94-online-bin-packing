#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
unset PYTHONOPTIMIZE VERIFY_TRACE VERIFY_FIRST VERIFY_LOWER
export PYTHONDONTWRITEBYTECODE=1 V4_REQUIRED=1 CLAIM_C=8779
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cc -O2 -std=c11 verify/v4.c -lgmp -o "$tmp/v4"
args=(certificate/bounds certificate/proportions certificate/duals)
reject() {
    local expected="$1"
    shift
    if "$@" >"$tmp/output" 2>&1; then echo "Unexpected pass"; exit 1; fi
    grep -q "$expected" "$tmp/output" || { cat "$tmp/output"; exit 1; }
    echo "Rejected as expected ($expected)"
}
export C94_SEED=$(cat experiments/seed.txt)
export C94_WITNESS=1
reject 'incorrect witness' "$tmp/v4" "${args[@]}" 2 certificate/bands
reject 'incorrect witness' python3 verify/exact.py "${args[@]}" 2 --bands certificate/bands
C94_WITNESS=$(cat experiments/witness.txt)
reject 'witness above target' "$tmp/v4" "${args[@]}" 15703897/10000000 certificate/bands
reject 'witness above target' python3 verify/exact.py "${args[@]}" 15703897/10000000 --bands certificate/bands
export C94_SEED=1
reject 'incorrect seed' "$tmp/v4" "${args[@]}" 2 certificate/bands
reject 'incorrect seed' python3 verify/exact.py "${args[@]}" 2 --bands certificate/bands
