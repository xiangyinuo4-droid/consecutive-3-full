#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lean --version
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
if grep -nEr '(^|[[:space:]])(sorry|admit|axiom|unsafe)[[:space:]]*($|[[:space:]])' --include='*.lean' Twelve Twelve.lean Audit.lean; then
  echo 'Inspect placeholder or unsafe declaration before continuing.' >&2
  exit 1
fi
lake build Twelve Twelve.WithNative 2>&1 | tee "$out/build.log"
lake env lean Audit.lean | tee "$out/audit.txt"
if grep -Eq 'sorryAx|declaration uses .sorry.' "$out/audit.txt" "$out/build.log"; then
  echo 'Unexpected placeholder' >&2
  exit 1
fi
grep -F "'Twelve.Paper.no_pair' depends on axioms" "$out/audit.txt" | grep -Fq 'Lean.ofReduceBool'
for thm in Coefficients.rules all_tests quartic_of_pointwise reduction_pointwise; do
  grep -Fq "'Twelve.Paper.$thm' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/audit.txt"
done
echo 'Verified conditional statement and expected kernel/compiler dependencies.'
if [[ "${1:-}" == --save-logs ]]; then
  cp "$out/build.log" "$out/audit.txt" .
fi
