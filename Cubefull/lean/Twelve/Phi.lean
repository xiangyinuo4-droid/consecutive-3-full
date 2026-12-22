import Twelve.Euler
import Twelve.Pi

/-! # Normalization of the constant term in the two-layer profile

The scalar and Archimedean contributions below are endpoint evaluations as
in §4.2 of the cited preprint. The reduction and numerical estimate are proved
here, including the bounds for the Euler–Mascheroni constant and π.
-/
namespace Twelve
open Real

noncomputable def phiX : ℝ :=
  (69*log 2 - 7*log 3 - 15*log 5 - 9*(eulerGamma + log (2*π))) / 18

noncomputable def xlog (x : ℝ) : ℝ := x * log x

theorem phi_endpoints :
    (2 * (xlog 1 - xlog (1/4) - xlog (3/4) - (3/4)*(eulerGamma + log (2*π)))
      + (xlog 2 - 2*xlog (5/4) + xlog (1/2))
      + (log 2 + log 3 / 3)) / 3 = phiX := by
  have h4 : log 4 = 2 * log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
    norm_num
  unfold xlog phiX
  rw [log_div (by norm_num : (1:ℝ) ≠ 0) (by norm_num : (4:ℝ) ≠ 0),
      log_div (by norm_num : (3:ℝ) ≠ 0) (by norm_num : (4:ℝ) ≠ 0),
      log_div (by norm_num : (5:ℝ) ≠ 0) (by norm_num : (4:ℝ) ≠ 0),
      log_div (by norm_num : (1:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0),
      Real.log_one, h4]
  ring

set_option maxHeartbeats 650000 in
private theorem log_pi_half_lower : (0.45158:ℝ) < log (π/2) := by
  refine lt_of_lt_of_le ?_ (Real.log_le_log (by norm_num : (0:ℝ) < 3.14159/2)
    (show (3.14159:ℝ)/2 ≤ π/2 by linarith [pi_lower]))
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  refine lt_of_le_of_lt (Real.exp_bound' (by norm_num) (by norm_num) (n := 9) (by decide)) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

set_option maxHeartbeats 650000 in
private theorem log_five_quarters_lower : (0.223143:ℝ) < log (5/4) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  refine lt_of_le_of_lt (Real.exp_bound' (by norm_num) (by norm_num) (n := 8) (by decide)) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem phi_upper : phiX < -0.31891 := by
  have h4 : log 4 = 2 * log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
    norm_num
  have hp := log_pi_half_lower
  have h5 := log_five_quarters_lower
  rw [log_div Real.pi_pos.ne' (by norm_num)] at hp
  rw [log_div (by norm_num) (by norm_num), h4] at h5
  unfold phiX
  rw [log_mul (by norm_num) Real.pi_pos.ne']
  linarith [log_two_lb_strong, log_two_ub_strong, log_three_lb_strong, gamma_lower]

end Twelve
