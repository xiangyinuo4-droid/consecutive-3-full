import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Rational enclosures of logarithms using the exponential series.
All numerical comparisons are kernel checked. -/
namespace Twelve

open Real

set_option maxHeartbeats 700000 in
theorem log_two_lb_strong : (0.69314718 : ℝ) < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  refine lt_of_le_of_lt (Real.exp_bound' (by norm_num) (by norm_num) (n := 11) (by decide)) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

set_option maxHeartbeats 700000 in
theorem log_two_ub_strong : Real.log 2 < (0.69314719 : ℝ) := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 11)
  norm_num [Finset.sum_range_succ, Nat.factorial]

set_option maxHeartbeats 700000 in
theorem log_three_halves_lb : (0.40546510 : ℝ) < Real.log (3/2) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  refine lt_of_le_of_lt (Real.exp_bound' (by norm_num) (by norm_num) (n := 10) (by decide)) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

set_option maxHeartbeats 700000 in
theorem log_three_halves_ub : Real.log (3/2) < (0.40546511 : ℝ) := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 10)
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem log_three_lb_strong : (1.09861228 : ℝ) < Real.log 3 := by
  have h := log_three_halves_lb
  rw [Real.log_div (by norm_num) (by norm_num)] at h
  linarith [log_two_lb_strong]

theorem log_three_ub_strong : Real.log 3 < (1.09861230 : ℝ) := by
  have h := log_three_halves_ub
  rw [Real.log_div (by norm_num) (by norm_num)] at h
  linarith [log_two_ub_strong]

theorem log_two_lb : (693/1000 : ℝ) < Real.log 2 := by
  linarith [log_two_lb_strong]

theorem log_two_ub : Real.log 2 < (694/1000 : ℝ) := by
  linarith [log_two_ub_strong]

theorem log_three_ub : Real.log 3 < (1099/1000 : ℝ) := by
  linarith [log_three_ub_strong]

theorem short_flag_cost : Real.log 2 / 2 - Real.log 3 / 4 < 0.071921 := by
  linarith [log_two_ub_strong, log_three_lb_strong]

theorem long_flag_cost : Real.log 2 / 2 + Real.log 3 / 4 < 0.621227 := by
  linarith [log_two_ub_strong, log_three_ub_strong]

end Twelve
