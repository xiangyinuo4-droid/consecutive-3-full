import Twelve.Average
import Twelve.NativeCheck

namespace Twelve.Paper

/-- The external input is a quantified statement, not a declared axiom.
The finite interval uses the Lean compiler. -/
theorem prime_exponent (P : PointwiseInput) : Target :=
  reduction_pointwise P nativeCert54

theorem no_adjacent (P : PointwiseInput) (n : ℕ) (hn : 0 < n) :
    ¬ (CubeFull n ∧ CubeFull (n+1)) :=
  (product_iff n hn).mpr (prime_exponent P n hn)

theorem no_pair (P : PointwiseInput) :
    ¬ ∃ n : ℕ, 0 < n ∧ CubeFull n ∧ CubeFull (n+1) := by
  rintro ⟨n,hn,ha,hb⟩
  exact no_adjacent P n hn ⟨ha,hb⟩

end Twelve.Paper
