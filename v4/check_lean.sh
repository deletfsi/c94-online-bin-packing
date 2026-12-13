#!/usr/bin/env bash
# Rebuild the complete endpoint from Lean sources. No solver or Python numerical result is read by Lean.
set -euo pipefail
cd "$(dirname "$0")/formal"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-1}
unset PYTHONOPTIMIZE
ulimit -s 131072
export PYTHONDONTWRITEBYTECODE=1
lean --version
if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide|implemented_by|unsafe|ofReduceBool)([^[:alnum:]_]|$)' C94/*.lean C94.lean Audit.lean endpoint/*.lean; then exit 1; fi
if [[ "${1:-}" == --fetch ]]; then
  mapfile -t mods < <(sed -nE 's/^(public )?import (Mathlib[^ ]*).*/\2/p' C94/*.lean | LC_ALL=C sort -u)
  lake exe cache get "${mods[@]}"
fi
lake build C94
mkdir -p ../run
lake env lean Audit.lean > ../run/base.log
python3 ../audit.py Audit.lean ../run/base.log

raw=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$(python3 -c 'import os,sys; print(os.pathsep.join(os.path.abspath(x) for x in sys.argv[1].split(os.pathsep) if x))' "$raw")"

cd endpoint
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
compileModule() {
  echo "Building $1"
  lean -DautoImplicit=false -o "$out/$1.olean" "$1.lean"
}
export out
export -f compileModule
for m in Fast Chart Prices PriceSound Extras Join Meaning Dom Special Connection;do compileModule "$m";done
for ((j=2;j<984;j+=50));do compileModule W$j;done
compileModule VerifiedChart
compileModule Certificate
printf 'K%02d\n' {0..99} | xargs -P "${JOBS:-1}" -n1 bash -c 'compileModule "$1"' _
for ((j=0;j<20;j++));do compileModule Pack$j;done
compileModule Assemble
compileModule Finish
lean Review.lean > ../../run/review.log
cat ../../run/review.log
python3 ../../audit.py Review.lean ../../run/review.log
echo "PASS v4 global_result and endpoint, 51 base audits and 12 upper-bound audits."
