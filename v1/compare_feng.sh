#!/usr/bin/env bash
# Optional comparison against the certificate used in PR 621.
# Inputs: the two unmodified git checkouts described in README.md.
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1 V4_REQUIRED=1 CLAIM_C=7015
unset PYTHONOPTIMIZE VERIFY_FIRST VERIFY_TRACE VERIFY_LOWER VERIFY_NATURAL_LOWER VERIFY_HISTORICAL HISTORICAL_ONLY
upstream=$(cd "$1" && pwd)
candidate=$(cd "$2" && pwd)
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
git -C "$upstream" archive 5ce59e34645335e3b0a3c98030d94f0182ae010a online-bin-packing-v4/certificate | tar -x -C "$tmp"
git -C "$candidate" archive 93732c617e810fe988b2ea64f05034a0b3e72a02 multi/proposal.json multi/expected.json multi/row-maxima.txt | tar -x -C "$tmp"
d="$tmp/online-bin-packing-v4/certificate"
python3 - "$d" "$tmp/multi" <<'PY'
import hashlib,json,sys
from fractions import Fraction as F
from pathlib import Path
d,p=map(Path,sys.argv[1:])
entries=json.loads((p/'proposal.json').read_text())['shares']
changes={(j,k):F(x) for j,k,x in entries}
assert len(entries)==len(changes)==34
assert set(j for j,_ in changes)=={579,612,722,744,869,883}
lines=[r.split() for r in (d/'proportions').read_text().splitlines()]
raw=''.join(f'{j} {k} {changes.get((int(j),int(k)),v)}\n' for j,k,v in lines)
assert hashlib.sha256(raw.encode()).hexdigest()=='4ab2a33e449097b91a834def8b69ce6806965ed29d860af45db699563f86c8b9'
(d/'proportions').write_bytes(raw.encode())
PY
r=38734681355801693058780937995657210652343/24664244410200402831572701758750000000000
cc -O2 -std=c11 verify/v4.c -lgmp -o "$tmp/v4"
VERIFY_TRACE="$tmp/gmp.trace" "$tmp/v4" "$d/bounds" "$d/proportions" "$d/duals" "$r" "$d/bands" > "$tmp/gmp.txt"
VERIFY_TRACE="$tmp/fraction.trace" python3 verify/exact.py "$d/bounds" "$d/proportions" "$d/duals" "$r" --bands "$d/bands" > "$tmp/fraction.txt"
cmp "$tmp/gmp.txt" "$tmp/fraction.txt"
cmp "$tmp/gmp.trace" "$tmp/fraction.trace"
cmp "$tmp/gmp.trace" "$tmp/multi/row-maxima.txt"
cat "$tmp/gmp.txt"
python3 - "$tmp/multi/expected.json" "$tmp/gmp.txt" <<'PY'
import json,sys
from pathlib import Path
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
getcontext().prec=40
feng=F(json.loads(Path(sys.argv[1]).read_text())['maximum'])
assert feng==F(Path(sys.argv[2]).read_text().split()[3])
song,v1=[F(Path('results/'+n+'.txt').read_text().split()[3]) for n in ('song','maximum')]
assert v1<song<feng
print('All 2322 rows agree byte for byte with the pinned certificate.')
print('Exact arithmetic: v1 < Song < Feng.')
for name,q in [('Feng',feng),('Song',song)]:
 d=q-v1
 print(name,'minus v1 =',d,'=',D(d.numerator)/d.denominator,'(decimal approximation)')
PY
