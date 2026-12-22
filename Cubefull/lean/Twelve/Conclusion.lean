import Twelve.AllPlaces

/-! End-to-end application of the quartic comparison.
No assumption here supplies local scores on this particular cover. -/
namespace Twelve.Paper
open Real Finset

theorem large (H : QuarticComparison)
    {n : ℕ} (hn : 0 < n) (hl : 2^54 ≤ n+1)
    (fn : CubeFull n) (fn' : CubeFull (n+1)) : False := by
  obtain ⟨a,b,o⟩ := orient_exists n
  have ab : CubeFull a ∧ CubeFull b := by
    rcases o.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨fn,fn'⟩
    · exact ⟨fn',fn⟩
  obtain ⟨u,hq⟩ := has_quartic_data hn o
  have hb8 : 8 < ‖(b:ℂ)‖ := by
    rw [Complex.norm_natCast]
    exact_mod_cast (show 8 < b by rcases o.1 with h|h <;> omega)
  have hp : 0 < a ∧ 0 < b := by rcases o.1 with h|h <;> omega
  have hplus : (a:ℂ)+b ≠ 0 := by
    rw [← Nat.cast_add]
    exact Nat.cast_ne_zero.mpr (by omega)
  have nonreal := Cover.all_nonreal (Nat.cast_ne_zero.mpr hp.1.ne')
    (Nat.cast_ne_zero.mpr hp.2.ne') (pair_coeffs o).1 hplus hb8 u hq.1 hq.2.1

  have hroot (i) : (form a b).eval (u i ^ 3) = 0 := by
    rw [form_eval]
    exact (Cover.quartic_iff (pair_coeffs o).1).mpr (hq.2.1 i)
  have hne (i) : u i ≠ 0 := by
    have hx := (Cover.avoid (Nat.cast_ne_zero.mpr hp.1.ne')
      (Nat.cast_ne_zero.mpr hp.2.ne') (pair_coeffs o).1 (hq.2.1 i)).1
    intro he
    simp [he] at hx
  have pr (p) (h : p ∈ support a b) : Nat.Prime p := by
    simp only [support, mem_insert,mem_union] at h
    rcases h with rfl|h|h
    · decide
    · exact Nat.prime_of_mem_primeFactors h
    · exact Nat.prime_of_mem_primeFactors h
  have pair : a+1=b ∨ b+1=a := by rcases o.1 with h|h <;> omega
  have hgain : totalTest a b ≤ archMean u + phiX :=
    H (form a b) u hq.1 hroot hne nonreal (support a b) (fun p => test p a b) pr
      (all_tests hp.1 hp.2 ab.1 ab.2 o.2 pair)
  have low := sum_rates hp.1 hp.2 ab.1 ab.2 o.2
  have hab : n ≤ a ∧ n ≤ b := by rcases o.1 with h|h <;> omega
  obtain ⟨hs,hw⟩ := pair_coeffs o
  have hl' : (2:ℝ)^54 ≤ (n:ℝ)+1 := by exact_mod_cast hl
  have hN : (0:ℝ) < n := by exact_mod_cast hn
  have ha := Cover.arch_from_fibre hl' hs hw u hq.2.1 hq.2.2
  have la := log_le_log hN (show (n:ℝ) ≤ a by exact_mod_cast hab.1)
  have lb := log_le_log hN (show (n:ℝ) ≤ b by exact_mod_cast hab.2)
  have h2 := log_le_log (show (0:ℝ) < 2^54 by norm_num) hl'
  rw [log_pow] at h2
  norm_num at h2
  have hdiv : 1/(n:ℝ) ≤ 1/10000 := (div_le_div_of_nonneg_left (by norm_num)
    (by norm_num) (show (10000:ℝ) ≤ n by linarith))
  have hx := log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1)/n by positivity)
  rw [log_div (by positivity) hN.ne', add_div, div_self hN.ne'] at hx
  linarith only [low,ha,hgain,phi_upper,la,lb,h2,hdiv,hx,log_two_lb,log_two_ub,log_three_ub]

theorem reduction (H : QuarticComparison) (check : finiteCert (2^54) = true) : Target := by
  intro n hn
  apply (product_iff n hn).mp
  rintro ⟨fn,fn'⟩
  rcases le_total (n+1) (2^54) with hs|hl
  · exact finiteCheck_of_cert check n hn hs fn fn'
  · exact large H hn hl fn fn'

end Twelve.Paper
