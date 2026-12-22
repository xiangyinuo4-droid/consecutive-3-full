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

## Mathematical boundary

* The external premise is `PointwiseInput` in `Twelve/Average.lean`. For arbitrary monic integral quartics with distinct nonzero roots and nonreal marks it asserts the existence of local models, their test inequalities, archimedean enumeration and one spectral upper bound per mark. Appendix B of the paper derives it mathematically from the two cited preprints. Its realization in actual Fontaine rings and the source spectral theorem have no Lean proofs in this project.
* Read `Pointwise.lean` for the five local tests. `Representatives.lean` derives compatibility of chosen coefficients modulo integral elements. `Principle.lean` describes the quartic comparison, derived in Lean by `quartic_of_pointwise`. The external premise does not specify any coefficients of this paper's quartic, the two local rates, the cutoff, or the exclusion of cubefull pairs.
* `ScoresOdd.lean`, `ScoresTwo.lean` and `ScoresThree.lean` derive the actual lower tests. `AllPlaces.lean` also checks the zero score away from the support. `Conclusion.lean` derives the large-case contradiction using the algebraic and archimedean estimates. The first-order computations operate on abstract local data.
* `Finite.lean` proves coverage of the integer enumeration and correctness of its Boolean certificate. `reduction_pointwise` takes that certificate as a premise, with only the ordinary kernel axioms. `NativeCheck.lean` supplies the certificate up to and including 2^54 via `native_decide`. This adds trust in the compiler through `Lean.ofReduceBool`. `KernelSample.lean` gives a kernel-only check up to 2^18.
* The source contains no placeholder proofs or user-declared axioms. The output of `#print axioms` omits explicit parameters. Always read the theorem type as well. This development is not an unconditional proof of the number-theoretic statement.

## References

The analytic references used in the manuscript are the following fixed versions.
- [S · Absolute spectral height inequalities on the projective line](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf)
- [B · Beal’s conjecture and primes of order three](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/paper.pdf)
