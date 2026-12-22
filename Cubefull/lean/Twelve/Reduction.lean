import Twelve.Comparison
import Twelve.Radicals

namespace Twelve

/-- This existence assertion has no spectral or number-field hypotheses. -/
theorem has_quartic_data {n a b : ℕ} (hn : 0 < n) (h : Oriented n a b) :
    ∃ u, QuarticData a b u := by
  have hab : 0 < a ∧ 0 < b := by rcases h.1 with ho|ho <;> omega
  have hA : (a:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hab.1.ne'
  have hB : (b:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hab.2.ne'
  have hAB : (a:ℂ)+b ≠ 0 := by
    rw [← Nat.cast_add]
    exact Nat.cast_ne_zero.mpr (by omega)
  exact Cover.four_cubes_explicit hA hB (pair_coeffs h).1 hAB

def Target : Prop := ∀ n : ℕ, 0 < n →
    ∃ p : ℕ, Nat.Prime p ∧
      ((n*(n+1)).factorization p = 1 ∨ (n*(n+1)).factorization p = 2)

end Twelve
