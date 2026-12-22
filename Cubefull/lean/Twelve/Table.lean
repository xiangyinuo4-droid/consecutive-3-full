import Twelve.Log

/-! # Explicit formula in table (9) of Twelve

When 0 < w ≤ d ≤ c and d / w ≤ 4, the breakpoints are
p = d/w and q = min 4 ((2c-d)/w).  The three integrand numerators
are wz, d and 2c−wz. The expressions below give the resulting formula
and prove its numerical lower bounds; no theory of integration is used.
-/
namespace Twelve

noncomputable def S₀ : ℝ := Real.log 2 / 2 - Real.log 3 / 4
noncomputable def S₁ : ℝ := Real.log 2 / 2 + Real.log 3 / 4

noncomputable def gain (s c d w : ℝ) : ℝ :=
  let p := d/w
  let q := min 4 ((2*c-d)/w)
  (2/3) * (w * (Real.log (p*q/4) - s) + w + (2*c-d)/q - c/2)

set_option maxHeartbeats 600000 in
private theorem log_base_short : (0.078177 : ℝ) < Real.log (625/578) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  refine lt_of_le_of_lt (Real.exp_bound' (by norm_num) (by norm_num) (n := 6) (by decide)) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

set_option maxHeartbeats 600000 in
private theorem log_base_long : (0.614705 : ℝ) < Real.log (625/338) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  refine lt_of_le_of_lt (Real.exp_bound' (by norm_num) (by norm_num) (n := 10) (by decide)) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

set_option maxHeartbeats 600000 in
private theorem log_inc_short : (0.081643 : ℝ) < Real.log (625/576) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  refine lt_of_le_of_lt (Real.exp_bound' (by norm_num) (by norm_num) (n := 6) (by decide)) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

set_option maxHeartbeats 600000 in
private theorem log_inc_long : (0.602210 : ℝ) < Real.log (2500/1369) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  refine lt_of_le_of_lt (Real.exp_bound' (by norm_num) (by norm_num) (n := 10) (by decide)) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

set_option maxHeartbeats 600000 in
private theorem log_even_long : (0.616186 : ℝ) < Real.log (50/27) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  refine lt_of_le_of_lt (Real.exp_bound' (by norm_num) (by norm_num) (n := 10) (by decide)) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem gain_base_short : 0.8190 < gain S₀ 3 2 1.36 := by
  norm_num [gain, S₀, min_def]
  linarith [log_base_short, short_flag_cost]

theorem gain_base_long : 0.3821 < gain S₁ 3 2 1.04 := by
  norm_num [gain, S₁, min_def]
  linarith [log_base_long, long_flag_cost]

theorem gain_inc_short : 0.3097 < gain S₀ 1 1 0.48 := by
  norm_num [gain, S₀, min_def]
  linarith [log_inc_short, short_flag_cost]

theorem gain_inc_long : 0.1552 < gain S₁ 1 1 0.37 := by
  norm_num [gain, S₁, min_def]
  linarith [log_inc_long, long_flag_cost]

theorem gain_even_short : 0.226 < gain S₀ (7/4) (1/2) 0.5 := by
  norm_num [gain, S₀, min_def]
  linarith [short_flag_cost]

theorem gain_even_long : 0.0955 < gain S₁ (7/4) (1/2) 0.27 := by
  norm_num [gain, S₁, min_def]
  linarith [log_even_long, long_flag_cost]

theorem gain_three_short : 0.226 < gain S₀ (3/2) (1/2) 0.5 := by
  norm_num [gain, S₀, min_def]
  linarith [short_flag_cost]

end Twelve
