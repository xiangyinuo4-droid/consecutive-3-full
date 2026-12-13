import ThreeProblems
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace ConsecutiveThreeFull

/-- The usual real-exponent abc statement with a positive uniform multiplier. -/
def StandardABC : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ a b c : ℕ,
    0 < a → 0 < b → 0 < c → a+b=c → Nat.Coprime a b →
    (c : ℝ) ≤ C * (↑((a*b*c).primeFactors.prod id) : ℝ) ^ (1+ε)

private theorem power_step (c R K k : ℕ) (hk : 0 < k) :
    c^k ≤ K^k * R^(k+1) ↔
    (c : ℝ) ≤ (K : ℝ) * (R : ℝ) ^ (1 + 1/(k : ℝ)) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have he : (1 + 1/(k : ℝ)) * k = ((k+1 : ℕ) : ℝ) := by
    rw [add_mul, one_mul, div_mul_cancel₀ _ hk'.ne', Nat.cast_add, Nat.cast_one]
  have hr : (0:ℝ) ≤ R := Nat.cast_nonneg R
  have hm := mul_nonneg (Nat.cast_nonneg (α := ℝ) K)
    (Real.rpow_nonneg hr (1+1/(k:ℝ)))
  rw [← pow_le_pow_iff_left₀ (Nat.cast_nonneg c) hm hk.ne', mul_pow,
    ← Real.rpow_mul_natCast hr, he, Real.rpow_natCast]
  norm_cast

theorem abc_iff_standard : ABC ↔ StandardABC := by
  rw [abc_iff_integer]
  constructor
  · intro h ε hε
    obtain ⟨m,hm⟩ := exists_nat_one_div_lt hε
    let k := m+1
    have hk : 0 < k := Nat.succ_pos _
    have hε' : 1/(k:ℝ) ≤ ε := by simpa [k] using hm.le
    obtain ⟨K,hK⟩ := h k hk
    refine ⟨↑(K+1 : ℕ), by exact_mod_cast Nat.succ_pos K, ?_⟩
    intro a b c ha hb hc hab hcop
    subst c
    let R := rad (a*b*(a+b))
    have hR : 1 ≤ R := Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd (a*b*(a+b)))
      (Nat.mul_pos (Nat.mul_pos ha hb) (Nat.add_pos_left ha b))
    have hr : (1:ℝ) ≤ R := by exact_mod_cast hR
    have h1 := (power_step _ R K k hk).mp (hK a b ha hb hcop)
    exact h1.trans (mul_le_mul (by exact_mod_cast Nat.le_succ K)
      (Real.rpow_le_rpow_of_exponent_le hr (add_le_add_left hε' 1))
      (Real.rpow_nonneg (Nat.cast_nonneg R) _) (Nat.cast_nonneg _))
  · intro h k hk
    have hk' : (0:ℝ) < k := by exact_mod_cast hk
    obtain ⟨C,_,hC⟩ := h (1/(k:ℝ)) (one_div_pos.mpr hk')
    obtain ⟨K,hK⟩ := exists_nat_ge C
    refine ⟨K, fun a b ha hb hcop => (power_step _ _ K k hk).mpr ?_⟩
    exact (hC a b (a+b) ha hb (Nat.add_pos_left ha b) rfl hcop).trans
      (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (Nat.cast_nonneg _) _))

example : StandardABC ↔ ABC := abc_iff_standard.symm

theorem erdos366 (h : StandardABC) :
    ∃ N : ℕ, 0 < N ∧ ∀ a ≥ N, ¬ (Full 2 a ∧ Full 3 (a+1)) := mixed_eventually (abc_iff_standard.mpr h)
theorem erdos364 (h : StandardABC) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, ¬ (Full 2 n ∧ Full 2 (n+1) ∧ Full 2 (n+2)) := triple_eventually (abc_iff_standard.mpr h)
theorem erdos366_weaker (h : StandardABC) :
    ∃ N : ℕ, 0 < N ∧ ∀ a ≥ N, ¬ (Full 3 a ∧ Full 3 (a+1)) := double_eventually (abc_iff_standard.mpr h)

end ConsecutiveThreeFull
