import Twelve.Log
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! A direct Archimedean argument for the twelve-point cover.
Absorb the real sign into x. No use of Rouché's theorem. -/
noncomputable section
namespace Twelve
open Finset
open Real
local notation "r₀" => (1 / 32768 : ℝ)

def RootEq (W : ℝ) (x : ℂ) : Prop :=
  x^4 - W * x^3 + 18*x^2 - 27 = 0

theorem root_near {W : ℝ} {x : ℂ} (h : RootEq W x) (hx : r₀ ≤ ‖x‖) :
    ‖x - (W : ℂ)‖ ≤ (2:ℝ)^50 := by
  have eq : (x - W)*x^3 = 27 - 18*x^2 := by
    unfold RootEq at h
    linear_combination h
  have ub := norm_sub_le (27:ℂ) (18*x^2)
  rw [← eq, norm_mul, norm_pow, norm_mul, norm_pow, Complex.norm_ofNat,
    Complex.norm_ofNat] at ub
  have h1 := pow_le_pow_left₀ (by norm_num : 0 ≤ r₀) hx 3
  have h2 := mul_le_mul_of_nonneg_right hx (sq_nonneg ‖x‖)
  apply le_of_mul_le_mul_right _ (show 0 < ‖x‖^3 from pow_pos (by linarith) _)
  nlinarith only [ub,h1,h2]

theorem root_lower {W : ℝ} (hw : (2:ℝ)^57 ≤ W) {x : ℂ} (h : RootEq W x) :
    0 ≤ x.re + r₀ := by
  by_cases h' : r₀ ≤ ‖x‖
  · have h'' := (abs_le.mp ((Complex.abs_re_le_norm _).trans (root_near h h'))).1
    rw [Complex.sub_re, Complex.ofReal_re] at h''
    linarith
  · linarith [(abs_le.mp (Complex.abs_re_le_norm x)).1]

theorem one_large {W : ℝ} (hw : (2:ℝ)^57 ≤ W) (x : Fin 4 → ℂ)
    (h : ∀ i, RootEq W (x i)) (hs : ∑ i, x i = (W : ℂ)) :
    ∃ i, W - 2^50 ≤ ‖x i‖ ∧ ‖x i‖ ≤ W+3*r₀ ∧
      ∀ j, j ≠ i → ‖x j‖ < r₀ := by
  have hi : ∃ i, r₀ ≤ ‖x i‖ := by
    by_contra! he
    have h' : ‖∑ j, x j‖ ≤ ∑ _j : Fin 4, r₀ :=
      (norm_sum_le _ _).trans (sum_le_sum (fun j _ => (he j).le))
    rw [hs, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at h'
    norm_num at h'
    linarith
  obtain ⟨i,hi⟩ := hi
  have low (j) (hj : r₀ ≤ ‖x j‖) : W - (2:ℝ)^50 ≤ (x j).re := by
    have hj' := (abs_le.mp ((Complex.abs_re_le_norm _).trans (root_near (h j) hj))).1
    rw [Complex.sub_re, Complex.ofReal_re] at hj'
    linarith
  have other (j) (hj : j ≠ i) : ‖x j‖ < r₀ := by
    by_contra! hn
    have H : ∑ k ∈ ({i,j} : Finset (Fin 4)), ((x k).re+r₀) ≤
        ∑ k : Fin 4, ((x k).re+r₀) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k _ _ => root_lower hw (h k))
    rw [sum_insert (by simp [Ne.symm hj]), sum_singleton, sum_add_distrib,
        ← Complex.re_sum, hs, Complex.ofReal_re, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul] at H
    norm_num at H
    linarith [low i hi, low j hn]
  refine ⟨i, (low i hi).trans (Complex.re_le_norm _), ?_, other⟩
  have t : ‖∑ j ∈ univ.erase i, x j‖ ≤ ∑ _j ∈ univ.erase i, r₀ :=
    (norm_sum_le _ _).trans (sum_le_sum (fun j hj => (other j (mem_erase.mp hj).1).le))
  rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
    nsmul_eq_mul] at t
  have hsum := add_sum_erase univ x (mem_univ i)
  rw [hs] at hsum
  have ss := eq_sub_of_add_eq hsum
  have hnorm := norm_sub_le (W:ℂ) (∑ j ∈ univ.erase i, x j)
  rw [← ss, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at hnorm
  norm_num only at t
  linarith

def archMean (u : Fin 4 → ℂ) : ℝ :=
  log 3 / 4 + (∑ i, log (1+‖u i‖^2)) / 8

theorem arch_bound {M : ℝ} (hm : 2^54 ≤ M) (u : Fin 4 → ℂ)
    (h : ∀ i, RootEq (16*M-8) ((u i)^3))
    (hs : ∑ i, (u i)^3 = ((16*M-8:ℝ):ℂ)) :
    archMean u < log M/12 + log 2/3 + log 3/4 + 0.0004 := by
  have hpos : 0 < M := by linarith
  obtain ⟨i,hl,hu,ho⟩ := one_large (W := 16*M-8) (by linarith)
      (fun i => (u i)^3) h hs
  rw [norm_pow] at hl hu
  have big : (2:ℝ)^18 ≤ ‖u i‖ := by
    by_contra! hlt
    linarith [pow_lt_pow_left₀ hlt (norm_nonneg _) (by decide : 3 ≠ 0)]
  have hr : 0 < ‖u i‖ := by linarith
  have hdiv := (div_le_iff₀ (sq_pos_of_pos hr)).mpr
    (show 1 ≤ (1/(2:ℝ)^36)*‖u i‖^2 from by
      linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2^18) big 2])
  have hmain : log (1+‖u i‖^2) ≤ (2/3)*(4*log 2 + log M) + 1/2^36 := by
    have hlog := Real.log_le_log (pow_pos hr 3) (show ‖u i‖^3 ≤ 16*M from by linarith)
    rw [log_pow, show (16:ℝ) = 2^4 by norm_num, log_mul (by norm_num) hpos.ne', log_pow] at hlog
    have herror := Real.log_le_sub_one_of_pos (show 0 < (1+‖u i‖^2)/‖u i‖^2 from by positivity)
    rw [log_div (by positivity) (by positivity), log_pow, add_div, div_self (by positivity)] at herror
    norm_num at hlog herror hdiv
    linarith
  have rest : ∑ j ∈ univ.erase i, log (1+‖u j‖^2) ≤ ∑ _j ∈ univ.erase i, (1/(2:ℝ)^10) := by
    refine sum_le_sum fun j hj => ?_
    have hsmall := ho j (mem_erase.mp hj).1
    rw [norm_pow] at hsmall
    have h' : ‖u j‖ ≤ 1/32 := by
      apply le_of_not_gt
      intro hbad
      linarith [pow_lt_pow_left₀ hbad (by norm_num : (0 : ℝ) ≤ 1/32) (by decide : 3 ≠ 0)]
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < 1+‖u j‖^2 from by positivity),
      pow_le_pow_left₀ (norm_nonneg _) h' 2]
  rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
    nsmul_eq_mul] at rest
  norm_num at rest
  unfold archMean
  
  linarith
end Twelve
