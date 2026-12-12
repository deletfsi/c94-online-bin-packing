#!/usr/bin/env bash
# Regenerate the generated G2 files in isolation and check byte equality.
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp/formal/C94" "$tmp/formal/scripts"
cp formal/scripts/{gen_g2_cert,split_checks}.py "$tmp/formal/scripts/"
cp formal/C94/CertData.lean "$tmp/formal/C94/"
python3 formal/scripts/verify_data.py
python3 "$tmp/formal/scripts/gen_g2_cert.py" --cert-dir "$PWD/certificate"
python3 "$tmp/formal/scripts/split_checks.py"
count=0
for f in "$tmp"/formal/C94/{CertDuals,CertG2*}.lean; do
    cmp "$f" "formal/C94/$(basename "$f")"
    count=$((count+1))
done
test "$count" -eq 46
echo "Rebuilt $count G2 modules byte for byte."
