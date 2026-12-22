import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A dyadic chord certificate for π > 3.14159

Ten upper bounds for nested radicals, each rounded up at 16 decimal places.
Only the elementary sine series estimate on the unit interval is needed. -/
namespace Twelve
open Real

private theorem chord_step {n : ℕ} {x y : ℝ} (hx : sqrtTwoAddSeries 0 n ≤ x)
    (hy : 0 ≤ y) (h : 2+x ≤ y^2) :
    sqrtTwoAddSeries 0 (n+1) ≤ y := by
  rw [sqrtTwoAddSeries, Real.sqrt_le_left hy]
  exact (add_le_add_left hx _).trans h

private theorem chord10 : sqrtTwoAddSeries 0 10 ≤ 1.9999976469034039 := by
  have h₀ : sqrtTwoAddSeries 0 0 ≤ 0 := by simp
  have h₁ : sqrtTwoAddSeries 0 1 ≤ 1.4142135623730951 := chord_step (n := 0) h₀ (by norm_num) (by norm_num)
  have h₂ : sqrtTwoAddSeries 0 2 ≤ 1.8477590650225736 := chord_step (n := 1) h₁ (by norm_num) (by norm_num)
  have h₃ : sqrtTwoAddSeries 0 3 ≤ 1.9615705608064610 := chord_step (n := 2) h₂ (by norm_num) (by norm_num)
  have h₄ : sqrtTwoAddSeries 0 4 ≤ 1.9903694533443938 := chord_step (n := 3) h₃ (by norm_num) (by norm_num)
  have h₅ : sqrtTwoAddSeries 0 5 ≤ 1.9975909124103448 := chord_step (n := 4) h₄ (by norm_num) (by norm_num)
  have h₆ : sqrtTwoAddSeries 0 6 ≤ 1.9993976373924085 := chord_step (n := 5) h₅ (by norm_num) (by norm_num)
  have h₇ : sqrtTwoAddSeries 0 7 ≤ 1.9998494036782891 := chord_step (n := 6) h₆ (by norm_num) (by norm_num)
  have h₈ : sqrtTwoAddSeries 0 8 ≤ 1.9999623505652023 := chord_step (n := 7) h₇ (by norm_num) (by norm_num)
  have h₉ : sqrtTwoAddSeries 0 9 ≤ 1.9999905876191524 := chord_step (n := 8) h₈ (by norm_num) (by norm_num)
  have h₁₀ : sqrtTwoAddSeries 0 10 ≤ 1.9999976469034039 := chord_step (n := 9) h₉ (by norm_num) (by norm_num)
  exact h₁₀

private theorem small_sin_le {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) : sin x ≤ x := by
  have h := le_of_abs_le (Real.sin_bound (show |x| ≤ 1 by rwa [abs_of_nonneg hx]))
  rw [abs_of_nonneg hx] at h
  have hp := mul_le_mul_of_nonneg_left hx' (pow_nonneg hx 3)
  linarith [pow_nonneg hx 3]

theorem pi_lower : (3.14159:ℝ) < π := by
  have h := small_sin_le (x := π / 2^(10+2)) (by positivity) (by
    norm_num
    linarith [Real.pi_le_four])
  rw [sin_pi_over_two_pow_succ] at h
  have hr : (3.14159:ℝ)/2048 < √(2 - sqrtTwoAddSeries 0 10) := by
    apply Real.lt_sqrt_of_sq_lt
    linarith [chord10]
  rw [show (2:ℝ) ^ (10+2) = 4096 by norm_num] at h
  linarith

end Twelve
