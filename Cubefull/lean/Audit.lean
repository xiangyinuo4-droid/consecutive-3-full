import Twelve
import Twelve.WithNative

open Twelve Twelve.Paper
#print Twelve.CubeFull
#print Twelve.Target
#print Twelve.Paper.PointwiseInput
#print Twelve.Paper.Coefficients
#check Twelve.Paper.Coefficients.quotient_last
#print axioms Twelve.Paper.Coefficients.rules
#print Twelve.Paper.Rules
#print Twelve.Paper.FlagBasis
#print Twelve.Paper.FlagBasis.target
#print Twelve.Paper.FlagBasis.Coordinates
#print Twelve.Paper.FlagBasis.Eligible
#print Twelve.Paper.FlagBasis.Common
#print Twelve.Paper.Tests
#print Twelve.Paper.FarChart
#print Twelve.Paired.Model
#print Twelve.Paired.Model.Bounds
#print Twelve.Paired.trial
#print Twelve.Paired.Input
#print Twelve.Paired.truncated
#check Twelve.Paired.Model.frobenius
#print axioms Twelve.Paired.Model.frobenius
#check Twelve.Paired.Model.coarse
#print axioms Twelve.Paired.Model.coarse
#check Twelve.Paired.Model.retained_factor
#print axioms Twelve.Paired.Model.retained_factor
#check Twelve.Paired.masses
#print axioms Twelve.Paired.masses
#check Twelve.Paired.Input.score
#print axioms Twelve.Paired.Input.score
#check Twelve.Paired.Model.retained
#print axioms Twelve.Paired.Model.retained
#check Twelve.Paired.Model.second
#print axioms Twelve.Paired.Model.second
#check Twelve.Paired.Model.small
#print axioms Twelve.Paired.Model.small
#check Twelve.Paired.Model.large
#print axioms Twelve.Paired.Model.large
#check Twelve.Paired.Input.bound
#print axioms Twelve.Paired.Input.bound
#check Twelve.Paired.gain_formula
#print axioms Twelve.Paired.gain_formula
#check Twelve.Paired.gain_max
#print axioms Twelve.Paired.gain_max
#check Twelve.Paired.gain_pos
#print axioms Twelve.Paired.gain_pos
#check Twelve.Paired.at_half
#print axioms Twelve.Paired.at_half
#check Twelve.Paired.actual_calls
#print axioms Twelve.Paired.actual_calls
#check Twelve.Paper.FlagBasis.Coordinates.common
#print axioms Twelve.Paper.FlagBasis.Coordinates.common
#check Twelve.Paper.FlagBasis.Eligible.common
#print axioms Twelve.Paper.FlagBasis.Eligible.common
#check Twelve.Paper.FlagBasis.depth_iff
#print axioms Twelve.Paper.FlagBasis.depth_iff
#check Twelve.Paper.FlagBasis.target_norm
#print axioms Twelve.Paper.FlagBasis.target_norm
#check Twelve.Paper.FlagBasis.target_height
#print axioms Twelve.Paper.FlagBasis.target_height
#check Twelve.Paper.FlagBasis.standard
#print axioms Twelve.Paper.FlagBasis.standard
#check Twelve.Paper.Tests.from_chart
#print axioms Twelve.Paper.Tests.from_chart
#check Twelve.Paper.Tests.zero
#print axioms Twelve.Paper.Tests.zero
#check Twelve.Paper.FarChart.slots
#print axioms Twelve.Paper.FarChart.slots
#check Twelve.Paper.FarChart.actual
#print axioms Twelve.Paper.FarChart.actual
#check Twelve.Paper.FarChart.loss_le_of_integral
#print axioms Twelve.Paper.FarChart.loss_le_of_integral
#check Twelve.Paper.FarChart.bound_of_integral
#print axioms Twelve.Paper.FarChart.bound_of_integral
#check Twelve.Paired.Model.decompose
#print axioms Twelve.Paired.Model.decompose
#check BridgeAudit.independent_caps
#print axioms BridgeAudit.independent_caps
#check BridgeAudit.from_trials
#print axioms BridgeAudit.from_trials
#check BridgeAudit.numerical_separation
#print axioms BridgeAudit.numerical_separation
#check BridgeAudit.sixth_root
#print axioms BridgeAudit.sixth_root
#check BridgeAudit.chart_exact
#print axioms BridgeAudit.chart_exact
#check BridgeAudit.high_loss_optimal
#print axioms BridgeAudit.high_loss_optimal
#check BridgeAudit.wrong_trial
#print axioms BridgeAudit.wrong_trial
#check BridgeAudit.far_boundary
#print axioms BridgeAudit.far_boundary
#check Twelve.Paper.Tests.bound
#print axioms Twelve.Paper.Tests.bound
#print Twelve.Paper.Place
#print Twelve.Paper.QuarticComparison
#check Twelve.Paper.scores_odd
#check Twelve.Paper.scores_two
#check Twelve.Paper.scores_three
#check Twelve.Paper.all_tests
#check Twelve.Paper.quartic_of_pointwise
#check Twelve.Paper.large
#check Twelve.Paper.reduction_pointwise
#check Twelve.Paper.prime_exponent
#check Twelve.Paper.no_pair
#print axioms Twelve.Paper.all_tests
#print axioms Twelve.Paper.quartic_of_pointwise
#print axioms Twelve.Paper.reduction_pointwise
#print axioms Twelve.no_pair_le_pow18
#print axioms Twelve.finiteCheck_native
#print axioms Twelve.Paper.prime_exponent
#print axioms Twelve.Paper.no_pair

/- Check direct references in proof terms, separately from the dependency reports. -/
open Lean in
run_cmd do
  let env ← getEnv
  -- Lean lifts the coordinate proof in this definition into a generated theorem.
  -- Require both proof references without depending on its generated suffix.
  let slots := ``Twelve.Paper.FarChart.slots
  let standard := ``Twelve.Paper.FlagBasis.standard
  let some term := (env.find? slots).bind (fun d => d.value?)
    | throwError "Missing chart construction"
  let some witness := term.getUsedConstants.find? (fun n =>
      slots.isPrefixOf n && (((env.find? n).bind (fun d => d.value?)).any
        (fun b => b.getUsedConstants.contains standard)))
    | throwError "Missing identity-basis witness for {slots}"
  let edges : List (Name × Name) := [
    (``Twelve.Paper.no_pair, ``Twelve.Paper.no_adjacent),
    (``Twelve.Paper.no_adjacent, ``Twelve.Paper.prime_exponent),
    (``Twelve.Paper.prime_exponent, ``Twelve.Paper.reduction_pointwise),
    (``Twelve.Paper.reduction_pointwise, ``Twelve.Paper.quartic_of_pointwise),
    (``Twelve.Paper.quartic_of_pointwise, ``Twelve.Paper.Places.bound),
    (``Twelve.Paper.Places.bound, ``Twelve.Paper.Place.bound),
    (``Twelve.Paper.Place.bound, ``Twelve.Paper.Tests.bound),
    (``Twelve.Paper.Tests.bound, ``Twelve.Paper.Tests.from_chart),
    (``Twelve.Paper.Tests.bound, ``Twelve.Paper.Tests.zero),
    (``Twelve.Paper.Tests.zero, ``Twelve.Paper.Tests.from_chart),
    (``Twelve.Paper.Tests.from_chart, ``Twelve.Paper.FlagBasis.Eligible.common),
    (``Twelve.Paper.FlagBasis.Eligible.common, ``Twelve.Paper.FlagBasis.Coordinates.common),
    (``Twelve.Paper.FlagBasis.Coordinates.common, ``Twelve.Paper.FlagBasis.unimodular),
    (``Twelve.Paper.Tests.from_chart, ``Twelve.Paper.FlagBasis.target_height),
    (``Twelve.Paper.FlagBasis.target_height, ``Twelve.Paper.FlagBasis.target_norm),
    (``Twelve.Paper.Tests.bound, ``Twelve.Paper.FarChart.bound_of_integral),
    (``Twelve.Paper.FarChart.bound_of_integral, ``Twelve.Paper.FarChart.loss_le_of_integral),
    (``Twelve.Paper.FarChart.bound_of_integral, ``Twelve.Paper.FarChart.slots),
    (``Twelve.Paper.FarChart.bound_of_integral, ``Twelve.Paired.Input.bound),
    (slots, ``Twelve.Paper.FarChart.slotsFor),
    (slots, witness),
    (witness, standard),
    (``Twelve.Paper.FarChart.loss_le_of_integral, ``Twelve.Jet.chart_from_x),
    (``Twelve.Paired.Model.second, ``Twelve.Paired.Model.decompose),
    (``Twelve.Paired.Model.second, ``Twelve.Paired.Model.frobenius),
    (``Twelve.Paired.Input.bound, ``Twelve.Paired.Model.small),
    (``Twelve.Paired.Input.bound, ``Twelve.Paired.Model.large),
    (``Twelve.Paired.Model.large, ``Twelve.Paired.Model.second),
    (``Twelve.Paired.Model.second, ``Twelve.Paired.Model.retained),
    (``Twelve.Paired.Model.retained, ``Twelve.Paired.Model.retained_factor),
    (``Twelve.Paired.Input.bound, ``Twelve.Paired.Input.score),
    (``Twelve.Paired.Input.score, ``Twelve.Paired.masses)]
  for (src, dst) in edges do
    let some body := (env.find? src).bind (fun d => d.value?)
      | throwError "Missing proof of {src}"
    unless body.getUsedConstants.contains dst do
      throwError "Proof of {src} does not use {dst}"
    logInfo m!"Checked proof reference {src} → {dst}"
