# Consecutive cubefull integers · Lean 4

The main result is a conditional implication. In the namespace `Twelve.Paper` it has the following type.

```lean
theorem no_pair (P : PointwiseInput) :
    ¬ ∃ n : ℕ, 0 < n ∧ CubeFull n ∧ CubeFull (n+1)
```

Here `Twelve.CubeFull m` means ∀ prime p dividing m, p³ divides m. Only positive n are tested. `Twelve.Paper.prime_exponent` gives the equivalent conclusion about a prime of order one or two in n(n+1). The result concerns the weaker variant of Erdős Problem 366.

## Rebuild

Install elan and Git. Use the supplied Lean 4.19.0 toolchain and mathlib v4.19.0 manifest. The mathlib commit is `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The first build needs network access or an existing local cache.

```sh
lake exe cache get
bash verify.sh
```

The script builds both targets and prints the definitions, theorem signatures and dependencies. Use `bash verify.sh --save-logs` to replace the two bundled logs. To omit native evaluation, build only `lake build Twelve`. To inspect the audit after building both targets, run `lake env lean Audit.lean`.

## Chart assumptions in this revision

* [IntegralFlags.lean](Twelve/IntegralFlags.lean) specifies six ordered integer matrices. Each carries a determinant proof. Theorem `Coordinates.common` uses the determinant to recover the common order from the two row entries, even if one is zero. The normalized height uses the first row. Theorem `depth_iff` proves the derivative comparison at depth d ≤ c for two representatives differing by an integral element.
* [Pointwise.lean](Twelve/Pointwise.lean) uses one U and ζ in each `Tests` bundle. The `isolated` field is the external inequality for an eligible chart, a certified common order and a fixed weight. `Tests.from_chart` supplies that order and the height. `Tests.short` records the 1/2 correction at 3. A positive-order x gives the standard coordinates by `FlagBasis.standard`. The extra coefficient witness from `Earn.far` is required for `FarChart.loss_le_of_integral` and `FarChart.bound_of_integral`.
* [BridgeAudit.lean](Twelve/BridgeAudit.lean) contains supplementary proofs. `independent_caps` takes a uniform estimate for all independent choices with positive weights. `from_trials` uses uniqueness of weighted integrals to build the integration field. `far_boundary` assumes a coefficient model, the valuation of L₃ and a chart for x² = 3. It rules out an integral witness for x and gives loss 4/3. Its score upper bound also needs surjectivity of θφ onto integral elements. The example at 5 in Appendix B.3 is on paper only.
* `Audit.lean` checks 32 direct references in the proof terms. This includes both steps through a compiler-generated auxiliary theorem for the identity chart. The audit identifies the helper by its body, independently of its generated name. The auxiliary results in `BridgeAudit` are checked separately from the main implication.

## The zero-weight pair at 3

Section 3.3 and Appendix B of the manuscript correspond to [Twelve/Paired.lean](Twelve/Paired.lean). The definition `FarChart.slots` applies the input field `FarChart.slotsFor` to certified standard coordinates. It provides ring and valuation data at the loss of the chosen representative and a spectral inequality for any uniformly valid pair of upper bounds integrated over the three intervals. The evaluated field of the integral ring may be larger than the field of representatives.

1. `Model.Bounds` states the first bound on the lower kernel and the second on the additional kernel of the first upper reading. `Model.coarse` proves the truncated estimate.
2. `Model.decompose` uses bracket divisibility. `Model.retained_factor` cancels ξ in the integral domain, then `Model.second` proves the stronger second bound. `Model.small` includes r = 0 and 1/3.
3. `masses` evaluates four constant weighted integrals using the tagged sums of `Integral.lean`. `Input.score` and `Input.bound` turn the two reading bounds into J(ℓ) for every ℓ ≥ r. `Paper.Tests.bound` uses this theorem. The older `Twelve.paired_pivots` in `Spectral.lean` retains its restriction ℓ ≥ 1 and is unnecessary for this deduction.
4. `gain_formula`, `gain_pos`, `gain_max`, `at_half` and `actual_calls` compare lower bounds at the same loss. The maximum difference is 1/36 only at r = 1/2. Both formulas give identical values at 1 and 7/6.
5. `Audit.lean` checks the direct proof references from `no_pair` through `Input.bound` to both `retained_factor` and `masses`. It also prints the explicit model fields and theorem dependencies. The analytic identification of the readings and the integral inequality in `Input.integrate` are external.

## Mathematical boundary

* The external premise is `PointwiseInput` in `Twelve/Average.lean`. For arbitrary monic integral quartics with distinct nonzero roots and nonreal marks it asserts the existence of local models, their test inequalities, archimedean enumeration and one spectral upper bound per mark. Appendix B of the paper derives it mathematically from the two cited preprints. Its realization in actual Fontaine rings and the source spectral theorem have no Lean proofs in this project.
* Read `Pointwise.lean` for the isolated inequality and the five chart existence requirements. `Representatives.lean` derives compatibility of chosen coefficients modulo integral elements. `Principle.lean` describes the quartic comparison, derived in Lean by `quartic_of_pointwise`. The external premise does not specify any coefficients of this paper's quartic, the two local rates, the cutoff, or the exclusion of cubefull pairs.
* `ScoresOdd.lean`, `ScoresTwo.lean` and `ScoresThree.lean` derive the actual lower tests. `AllPlaces.lean` also checks the zero score away from the support. `Conclusion.lean` derives the large-case contradiction using the algebraic and archimedean estimates. The first-order computations operate on abstract local data.
* `Finite.lean` proves coverage of the integer enumeration and correctness of its Boolean certificate. `reduction_pointwise` takes that certificate as a premise, with only the ordinary kernel axioms. `NativeCheck.lean` supplies the certificate up to and including 2^54 via `native_decide`. This adds trust in the compiler through `Lean.ofReduceBool`. `KernelSample.lean` gives a kernel-only check up to 2^18.
* The source contains no placeholder proofs or user-declared axioms. The output of `#print axioms` omits explicit parameters. Always read the theorem type as well. This development is not an unconditional proof of the number-theoretic statement.

## References

The analytic references used in the manuscript are the following fixed versions.
- [S · Absolute spectral height inequalities on the projective line](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf)
- [B · Beal’s conjecture and primes of order three](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/paper.pdf)
