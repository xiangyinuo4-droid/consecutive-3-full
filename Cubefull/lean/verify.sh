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
grep -Fqx "'Twelve.Paper.no_pair' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]" "$out/audit.txt"
for thm in Paper.Coefficients.rules Paper.all_tests Paper.quartic_of_pointwise Paper.reduction_pointwise \
    Paired.Model.coarse Paired.Model.retained_factor Paired.masses Paired.Input.score \
    Paired.Model.frobenius Paired.Model.retained Paired.Model.second \
    Paired.Model.small Paired.Model.large Paired.Input.bound \
    Paired.gain_formula Paired.gain_max Paired.gain_pos \
    Paired.at_half Paired.actual_calls Paper.Tests.bound; do
  grep -Fq "'Twelve.$thm' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/audit.txt"
done
for thm in Twelve.Paper.FlagBasis.Coordinates.common Twelve.Paper.FlagBasis.Eligible.common Twelve.Paper.FlagBasis.depth_iff \
    Twelve.Paper.FlagBasis.target_norm Twelve.Paper.FlagBasis.target_height Twelve.Paper.FlagBasis.standard \
    Twelve.Paper.Tests.from_chart Twelve.Paper.Tests.zero Twelve.Paper.FarChart.slots \
    Twelve.Paper.FarChart.actual Twelve.Paper.FarChart.loss_le_of_integral Twelve.Paper.FarChart.bound_of_integral \
    Twelve.Paired.Model.decompose BridgeAudit.independent_caps BridgeAudit.from_trials \
    BridgeAudit.numerical_separation BridgeAudit.sixth_root BridgeAudit.chart_exact \
    BridgeAudit.high_loss_optimal BridgeAudit.wrong_trial BridgeAudit.far_boundary; do
  grep -Fqx "'$thm' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/audit.txt"
done
test "$(grep -c '^Checked proof reference ' "$out/audit.txt")" -eq 32
echo 'Verified conditional statement, proof references and expected kernel/compiler dependencies.'
if [[ "${1:-}" == --save-logs ]]; then
  cp "$out/build.log" "$out/audit.txt" .
fi
