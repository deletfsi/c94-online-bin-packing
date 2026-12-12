#!/usr/bin/env bash
# Run in an extracted package with elan and the requested toolchain available.
set -euo pipefail
cd "$(dirname "$0")/formal"
unset PYTHONOPTIMIZE
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-1} PYTHONDONTWRITEBYTECODE=1
python3 scripts/verify_data.py
if [[ "${1:-}" == --fetch ]]; then
    mapfile -t mods < <(sed -nE 's/^(public )?import (Mathlib[^ ]*).*/\2/p' C94/*.lean | LC_ALL=C sort -u)
    lake exe cache get "${mods[@]}"
fi
# Build the calculation-heavy modules separately, especially on small machines.
lake build C94.CertG2Check0
for file in C94/CertG2Data*.lean C94/CertG2Part*.lean C94/CertG2Last*.lean; do
    name=$(basename "$file" .lean)
    lake build "C94.$name"
done
for i in 1 2 3 4; do lake build "C94.CertG2Check$i"; done
lake build C94.ProofAudit
audit=$(mktemp)
trap 'rm -f "$audit"' EXIT
lake env lean C94/ProofAudit.lean > "$audit"
cat "$audit"
cmp "$audit" ../results/axioms.txt
echo 'Lean build and axiom comparison passed.'
