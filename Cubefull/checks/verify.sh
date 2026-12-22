#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
python3 check.py | tee "$out/constants.txt"
g++ -O2 -std=c++17 -Wall -Wextra finite.cpp -o "$out/finite"
"$out/finite" | tee "$out/finite.txt"
diff -u constants.txt "$out/constants.txt"
diff -u finite.txt "$out/finite.txt"
