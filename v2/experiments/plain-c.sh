#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
unset VERIFY_HISTORICAL HISTORICAL_ONLY VERIFY_FIRST VERIFY_NATURAL_LOWER VERIFY_TRACE VERIFY_LOWER C94_WITNESS
export V4_REQUIRED=1 CLAIM_C=8779
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cc -std=c11 -O3 -Wall -Wextra ../v1/verify/v4.c -lgmp -o "$tmp/v4"
VERIFY_TRACE="$tmp/plain.trace" "$tmp/v4" certificate/bounds certificate/proportions certificate/duals 157039494/100000000 certificate/bands > "$tmp/plain.txt"
cmp "$tmp/plain.trace" results/maximum.trace
cmp "$tmp/plain.txt" results/unseeded.txt
cat "$tmp/plain.txt"
