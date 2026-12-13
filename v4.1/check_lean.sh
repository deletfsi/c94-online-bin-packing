#!/usr/bin/env bash
# Run from anywhere in a checkout containing both v4 and v4.1.
set -euo pipefail
cd "$(dirname "$0")"
here="$PWD"
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
ulimit -s 131072
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
case "${1:-}" in
  ''|--fetch|--env) ;;
  *) echo 'usage: check_lean.sh [--fetch | --env]' >&2; exit 2 ;;
esac
sha256sum -c --quiet SHA256SUMS
cd ../v4
sha256sum -c --quiet SHA256SUMS
cd formal
lean --version | grep -F 'version 4.36.0,'
if [[ "${1:-}" == --fetch ]]; then
  mapfile -t mods < <(sed -nE 's/^(public )?import (Mathlib[^ ]*).*/\2/p' C94/*.lean | LC_ALL=C sort -u)
  lake exe cache get "${mods[@]}"
fi
if [[ "${1:-}" != --env ]]; then
  raw=$(lake env printenv LEAN_PATH)
  LEAN_PATH=$(python3 -c 'import os,sys;print(os.pathsep.join(os.path.abspath(p) for p in sys.argv[1].split(os.pathsep) if p))' "$raw")
  export LEAN_PATH
fi
: "${LEAN_PATH:?Set LEAN_PATH for --env, or use --fetch with elan and Lake.}"
cd "$here"
python3 build.py
