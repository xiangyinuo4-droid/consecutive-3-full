import Twelve.Arch
import Twelve.Cover
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
Complex coordinates on the fibre. The four-root theorem takes only
the elementary root-existence statement for complex polynomials.
-/

namespace Twelve.Cover
open Polynomial
open scoped ComplexConjugate

theorem not_unit {a b u : ℂ} (hs : (a-b)^2 = 1) (hb : 8 < ‖b‖)
    (hf : Fibre a b (u^3)) : ‖u‖ ≠ 1 := by
  intro hu
  have hs' : ‖a-b‖ = 1 := by
    have h := congrArg (fun z : ℂ => ‖z‖) hs
    dsimp at h
    rw [norm_pow, norm_one] at h
    nlinarith [norm_nonneg (a-b)]
  have hu' : ‖u^3‖ = 1 := by rw [norm_pow, hu, one_pow]
  have eq := congrArg (fun z : ℂ => ‖z‖) (fibre_den hf)
  dsimp at eq
  rw [norm_mul, hs', one_mul, norm_mul, norm_mul, Complex.norm_ofNat,
      norm_pow (u^3), hu', one_pow, mul_one] at eq
  have bound : ‖den (u^3)‖ ≤ 2*4^3 := by
    unfold den
    rw [norm_mul, norm_pow (u^3 - 3)]
    apply mul_le_mul _ _ (by positivity) (by norm_num)
    · have t := norm_add_le (u^3) 1
      rw [hu', norm_one] at t
      exact t.trans (by norm_num)
    · apply pow_le_pow_left₀ (norm_nonneg _)
      have t := norm_sub_le (u^3) 3
      rw [hu', Complex.norm_ofNat] at t
      exact t.trans (by norm_num)
  linarith

theorem mark_nonreal {a b u ζ : ℂ} (hs : (a-b)^2 = 1) (hb : 8 < ‖b‖)
    (hf : Fibre a b (u^3)) (hζ : ζ^3 = 1) (hne : ζ ≠ 1) :
    1-u ≠ 0 ∧ ¬∃ r : ℝ, ζ - ζ^2*u = r*(1-u) := by
  have hu := not_unit hs hb hf
  have hz : ‖ζ‖ = 1 := by
    have hx := congrArg (fun z : ℂ => ‖z‖) hζ
    dsimp at hx
    rw [norm_pow, norm_one] at hx
    have hpos : 0 < ‖ζ‖^2 + ‖ζ‖ + 1 := by nlinarith [norm_nonneg ζ]
    have hzero : (‖ζ‖-1)*(‖ζ‖^2+‖ζ‖+1) = 0 := by linear_combination hx
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hpos.ne')
  have hn : ζ ≠ 0 := by intro h; simp [h] at hz
  have hc : conj ζ = ζ^2 := by
    apply mul_left_cancel₀ hn
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one,
      ← pow_succ', hζ]
  have hc' : conj (ζ^2) = ζ := by rw [← hc, starRingEnd_self_apply]
  have hdiff : ζ-ζ^2 ≠ 0 := by
    rw [show ζ-ζ^2 = ζ*(1-ζ) by ring]
    exact mul_ne_zero hn (sub_ne_zero.mpr (Ne.symm hne))
  constructor
  · intro h
    rw [← sub_eq_zero.mp h, norm_one] at hu
    exact hu rfl
  · rintro ⟨r, hr⟩
    have hr' := congrArg (starRingEnd ℂ) hr
    rw [map_sub, map_mul, map_mul, map_sub, map_one, hc', hc, Complex.conj_ofReal] at hr'
    have hh : (ζ-ζ^2)*(1-u*conj u) = 0 := by
      linear_combination (1-conj u)*hr - (1-u)*hr'
    have hmul := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hdiff)
    have hnrm := congrArg (fun z : ℂ => ‖z‖) hmul
    dsimp at hnrm
    rw [norm_one, norm_mul, Complex.norm_conj] at hnrm
    exact hu (by nlinarith [norm_nonneg u])

noncomputable def fourPoly (a b : ℂ) : ℂ[X] :=
  X^4 + (C (-(a-b)*(8*(a+b))) * X^3 + C 18 * X^2 + C (-27))

theorem four_spec (a b : ℂ) :
    (fourPoly a b).Monic ∧ (fourPoly a b).natDegree = 4 ∧
    -(fourPoly a b).nextCoeff = (a-b)*(8*(a+b)) := by
  have ht : (C (-(a-b)*(8*(a+b))) * X^3 + C (18 : ℂ) * X^2 + C (-27)).natDegree ≤ 3 := by
    apply natDegree_add_le_of_degree_le
    · apply natDegree_add_le_of_degree_le
      · exact (natDegree_C_mul_le ..).trans (by rw [natDegree_X_pow])
      · exact (natDegree_C_mul_le ..).trans (by rw [natDegree_X_pow]; decide)
    · rw [natDegree_C]; decide
  have hd : (fourPoly a b).natDegree = 4 := by
    unfold fourPoly
    rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
    rw [natDegree_X_pow]
    exact lt_of_le_of_lt ht (by decide)
  refine ⟨monic_X_pow_add (lt_of_le_of_lt (natDegree_le_iff_degree_le.mp ht)
    (by norm_num)), hd, ?_⟩
  unfold nextCoeff
  rw [hd]
  simp only [fourPoly, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]
  norm_num
  ring

theorem eval_four (a b x : ℂ) : (fourPoly a b).eval x = quartic a b x := by
  simp only [fourPoly, eval_add, eval_pow, eval_mul, eval_X, eval_C, quartic]
  ring

theorem deriv_four (a b x : ℂ) :
    (derivative (fourPoly a b)).eval x = slope a b x := by
  simp only [fourPoly, derivative_add, derivative_C_mul, derivative_X_pow,
    derivative_C, eval_add, eval_mul, eval_C, eval_zero, eval_pow, eval_X, slope]
  norm_num
  ring

theorem four_roots (closed : ∀ q : ℂ[X], 0 < q.natDegree → ∃ u, q.eval u = 0)
    {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hs : (a-b)^2 = 1) :
    ∃ x : Fin 4 → ℂ, Function.Injective x ∧
      (∀ i, Fibre a b (x i)) ∧ ∑ i, x i = (a-b)*(8*(a+b)) := by
  obtain ⟨hm,hd,hcoef⟩ := four_spec a b
  have simple (x : ℂ) (hx : (fourPoly a b).eval x = 0) :
      (fourPoly a b).derivative.eval x ≠ 0 := by
    rw [eval_four, quartic_iff hs] at hx
    rw [deriv_four]
    exact slope_ne ha hb hs hx
  obtain ⟨S,cn,sm,mem⟩ := count_simple_vieta closed 4 (fourPoly a b) hm hd simple
  let e := (Finset.equivFinOfCardEq cn).symm
  refine ⟨fun i => (e i).val, ?_, ?_, ?_⟩
  · intro i j hij
    exact e.injective (Subtype.ext hij)
  · intro i
    have h := (mem (e i).val).mp (e i).property
    rwa [eval_four, quartic_iff hs] at h
  · have eq := e.sum_comp (fun i => i.val)
    exact eq.trans ((S.sum_attach id).trans (sm.trans hcoef))

theorem four_cubes (closed : ∀ q : ℂ[X], 0 < q.natDegree → ∃ u, q.eval u = 0)
    {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hs : (a-b)^2 = 1) :
    ∃ u : Fin 4 → ℂ, Function.Injective (fun i => (u i)^3) ∧
      (∀ i, Fibre a b ((u i)^3)) ∧ ∑ i, (u i)^3 = (a-b)*(8*(a+b)) := by
  obtain ⟨x,hx,hf,hv⟩ := four_roots closed ha hb hs
  let u := fun i => (x i)^((3:ℂ)⁻¹)
  have eq (i) : (u i)^3 = x i := by
    simp [u]
  refine ⟨u, ?_, ?_, ?_⟩
  · intro i j h
    simp only [eq] at h
    exact hx h
  · intro i; rw [eq]; exact hf i
  · simp only [eq, hv]

/-- Choosing the sign affects the complex roots but leaves every norm unchanged. -/
theorem arch_coordinates {a b : ℂ} {M : ℝ}
    (hs : (a-b)^2 = 1) (hw : 8*(a+b) = ((16*M-8:ℝ):ℂ))
    (u : Fin 4 → ℂ) (hf : ∀ i, Fibre a b ((u i)^3))
    (hv : ∑ i, (u i)^3 = (a-b)*(8*(a+b))) :
    ∃ v : Fin 4 → ℂ, (∀ i, ‖v i‖ = ‖u i‖) ∧
      (∀ i, RootEq (16*M-8) ((v i)^3)) ∧ ∑ i, (v i)^3 = ((16*M-8:ℝ):ℂ) := by
  have signs := eq_or_eq_neg_of_sq_eq_sq (a-b) 1 (by rw [hs, one_pow])
  have h (i) := (quartic_iff hs).mpr (hf i)
  unfold quartic at h
  rcases signs with hp | hn
  · refine ⟨u,fun _ => rfl, ?_, ?_⟩
    · intro i
      unfold RootEq
      simpa only [hp,hw,one_mul] using h i
    · simpa only [hp,hw,one_mul] using hv
  · refine ⟨fun i => -u i,fun i => norm_neg _, ?_, ?_⟩
    · intro i
      unfold RootEq
      rw [← hw]
      have hi := h i
      rw [hn] at hi
      linear_combination hi
    · simp only [show ∀ z : ℂ, (-z)^3 = -z^3 by intro z; ring, Finset.sum_neg_distrib]
      rw [hv,hn,hw]
      ring

theorem arch_from_fibre {a b : ℂ} {M : ℝ} (hm : 2^54 ≤ M)
    (hs : (a-b)^2 = 1) (hw : 8*(a+b) = ((16*M-8:ℝ):ℂ))
    (u : Fin 4 → ℂ) (hf : ∀ i, Fibre a b ((u i)^3))
    (hv : ∑ i, (u i)^3 = (a-b)*(8*(a+b))) :
    archMean u < Real.log M/12 + Real.log 2/3 + Real.log 3/4 + 0.0004 := by
  obtain ⟨v,heq,h,hsum⟩ := arch_coordinates hs hw u hf hv
  have he : archMean v = archMean u := by simp only [archMean, heq]
  rw [← he]
  exact arch_bound hm v h hsum

end Twelve.Cover
