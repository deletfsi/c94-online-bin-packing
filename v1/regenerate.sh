#!/usr/bin/env bash
# Regenerate all seven generated G2 files in isolation and check byte equality.
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp/formal/C94" "$tmp/formal/scripts"
cp formal/scripts/gen_g2_cert.py "$tmp/formal/scripts/"
cp formal/C94/CertData.lean "$tmp/formal/C94/"
python3 formal/scripts/verify_data.py
python3 "$tmp/formal/scripts/gen_g2_cert.py" --cert-dir "$PWD/certificate"
for f in CertDuals CertG2 CertG2Check{0..4}; do
    cmp "$tmp/formal/C94/$f.lean" "formal/C94/$f.lean"
done
echo 'Rebuilt seven G2 modules byte for byte.'
