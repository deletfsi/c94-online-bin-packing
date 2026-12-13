#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
base=$PWD
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export PYTHONDONTWRITEBYTECODE=1
unset mode gam xmin xmax notiny
cd "$work"
date -u '+start %FT%TZ'
g++ -O3 -std=c++17 -shared -fPIC "$base/diversify.cpp" -o scan.so
cp scan.so grow.so
FROM="$base/start" sa=1.26 python3 -u "$base/multi.py" 1.569455 outcome 40 6300 45000 6300
diff -rq outcome "$base/../certificate"
date -u '+end %FT%TZ'
echo 'PASS identical 8 certificate files'
