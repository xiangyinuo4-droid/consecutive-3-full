import Twelve.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The Euler–Mascheroni constant via the limit of Hₙ − log n

The ordinary sequence is decreasing. Subtracting 1/(2n) makes it increasing,
by the quadratic lower bound for exp. The two inequalities give a certificate
for a lower bound from the single index n = 128.
-/

namespace Twelve

open Real Finset Filter Topology

noncomputable def gammaSeq (n : ℕ) : ℝ :=
  (∑ k ∈ range (n+1), 1/((k:ℝ)+1)) - log ((n:ℝ)+1)

noncomputable def gammaLow (n : ℕ) : ℝ :=
  gammaSeq n - 1/(2*((n:ℝ)+1))

noncomputable def eulerGamma : ℝ := ⨅ n, gammaSeq n

private theorem step (n : ℕ) :
    gammaSeq (n+1) - gammaSeq n =
      1/((n:ℝ)+1+1) - log (((n:ℝ)+1+1)/(n+1)) := by
  unfold gammaSeq
  rw [sum_range_succ _ (n+1), Nat.cast_add_one,
    Real.log_div (by positivity) (by positivity)]
  ring

private theorem lower_log_step {x : ℝ} (hx : 0 < x) :
    1/(x+1) ≤ log ((x+1)/x) := by
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos (by positivity))
  rw [inv_div]
  field_simp

private theorem upper_log_step {x : ℝ} (hx : 0 < x) :
    log ((x+1)/x) ≤ 1/(2*x) + 1/(2*(x+1)) := by
  rw [Real.log_le_iff_le_exp (by positivity)]
  apply le_trans _ (Real.quadratic_le_exp_of_nonneg (by positivity))
  have h : 0 ≤ 1/(8*x^2*(x+1)^2) := by positivity
  rw [← sub_nonneg]
  convert h using 1
  field_simp
  ring

theorem gammaSeq_antitone : Antitone gammaSeq := by
  refine antitone_nat_of_succ_le (fun n => ?_)
  rw [← sub_nonpos, step]
  exact sub_nonpos.mpr (lower_log_step (by positivity))

theorem gammaLow_mono : Monotone gammaLow := by
  apply monotone_nat_of_le_succ
  intro n
  unfold gammaLow
  rw [Nat.cast_add_one]
  have h := step n
  have k := upper_log_step (show 0 < (n:ℝ)+1 by positivity)
  have hh : 1/((n:ℝ)+1+1) = 2 * (1/(2*((n:ℝ)+1+1))) := by field_simp
  linarith

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2800000 in
theorem gammaLow_127 : (0.577210:ℝ) ≤ gammaLow 127 := by
  have h : log (128:ℝ) = 7 * log 2 := by
    rw [show (128:ℝ) = 2^7 by norm_num, Real.log_pow]
    norm_num
  unfold gammaLow gammaSeq
  norm_num [sum_range_succ]
  linarith [log_two_ub_strong]

theorem gammaSeq_lower (n : ℕ) : (0.577210:ℝ) ≤ gammaSeq n := by
  have hl (k : ℕ) : gammaLow k ≤ gammaSeq k := sub_le_self _ (by positivity)
  rcases le_total n 127 with h|h
  · exact gammaLow_127.trans ((hl _).trans (gammaSeq_antitone h))
  · exact gammaLow_127.trans ((gammaLow_mono h).trans (hl _))

theorem gamma_limit : Tendsto gammaSeq atTop (𝓝 eulerGamma) := by
  apply tendsto_atTop_ciInf gammaSeq_antitone
  exact ⟨0.577210, by rintro _ ⟨n,rfl⟩; exact gammaSeq_lower n⟩

theorem gamma_lower : (0.577210:ℝ) ≤ eulerGamma := le_ciInf gammaSeq_lower

end Twelve
