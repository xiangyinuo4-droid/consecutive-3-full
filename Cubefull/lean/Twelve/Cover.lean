import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Algebra of the degree-twelve fibre, with both orientations retained.
    The polynomial identities hold over any commutative ring. Branch exclusion
    and non-vanishing are over characteristic-zero fields. -/

namespace Twelve.Cover

section Algebra

variable {K : Type*} [CommRing K]

def num (x : K) := (x-1)*(x+3)^3
def den (x : K) := (x+1)*(x-3)^3
def quartic (a b x : K) := x^4 - (a-b)*(8*(a+b))*x^3 + 18*x^2 - 27
def Fibre (a b x : K) : Prop := b * num x = a * den x

theorem difference (x : K) : num x - den x = 16*x^3 := by
  unfold num den
  ring

theorem neg_num (x : K) : num (-x) = den x := by unfold num den; ring
theorem neg_den (x : K) : den (-x) = num x := by unfold num den; ring

theorem flip {a b x : K} (hf : Fibre a b x) : Fibre b a (-x) := by
  unfold Fibre at *
  rw [neg_num, neg_den]
  exact hf.symm

theorem fibre_den {a b x : K} (hf : Fibre a b x) :
    (a-b)*den x = 16*b*x^3 := by
  unfold Fibre at hf
  linear_combination b * difference x - hf

theorem fibre_num {a b x : K} (hf : Fibre a b x) :
    (a-b)*num x = 16*a*x^3 := by
  unfold Fibre at hf
  linear_combination a * difference x - hf

theorem signed_num {a b x : K} (hs : (a-b)^2 = 1) (hf : Fibre a b x) :
    num x = 16*((a-b)*a)*x^3 := by
  linear_combination (a-b) * fibre_num hf - num x * hs

theorem quartic_iff {a b x : K} (hs : (a-b)^2 = 1) :
    quartic a b x = 0 ↔ Fibre a b x := by
  unfold Fibre quartic num den
  constructor
  · intro h
    linear_combination -(a-b) * h - 8*(a+b)*x^3*hs
  · intro h
    linear_combination -(a-b) * h - (x^4+18*x^2-27)*hs

theorem mark_det (ζ u w : K) :
    (1-u)*(ζ-ζ^2*w) - (1-w)*(ζ-ζ^2*u) = (ζ-ζ^2)*(w-u) := by ring

/-- The quotient-rule numerator of the rational function's derivative. -/
theorem derivative_identity (x : K) :
    ((x+3)^3+3*(x-1)*(x+3)^2)*den x -
      num x*((x-3)^3+3*(x+1)*(x-3)^2) = -16*x^2*(x^2-9)^2 := by
  unfold num den
  ring

def slope (a b x : K) : K := 4*x^3 - 3*(a-b)*(8*(a+b))*x^2 + 36*x

theorem exact_taylor (a b x h : K) :
    quartic a b (x+h) = quartic a b x + h*slope a b x +
      h^2*(6*x^2+4*x*h+h^2-(a-b)*(8*(a+b))*(3*x+h)+18) := by
  unfold quartic slope
  ring

theorem slope_identity (a b x : K) :
    x*slope a b x - 3*quartic a b x = (x^2-9)^2 := by
  unfold quartic slope
  ring

open Polynomial

noncomputable def fibrePoly (a b : K) : K[X] :=
  X^12 + (C (-(a-b)*(8*(a+b))) * X^9 + C 18 * X^6 + C (-27))

theorem eval_fibrePoly (a b u : K) :
    (fibrePoly a b).eval u = quartic a b (u^3) := by
  simp only [fibrePoly, eval_add, eval_pow, eval_mul, eval_X, eval_C, quartic]
  ring

theorem fibrePoly_spec [Nontrivial K] (a b : K) :
    (fibrePoly a b).Monic ∧ (fibrePoly a b).natDegree = 12 := by
  have ht : (C (-(a-b)*(8*(a+b))) * X^9 + C (18 : K) * X^6 + C (-27)).natDegree ≤ 9 := by
    apply natDegree_add_le_of_degree_le
    · apply natDegree_add_le_of_degree_le
      · exact (natDegree_C_mul_le ..).trans (by rw [natDegree_X_pow])
      · exact (natDegree_C_mul_le ..).trans (by rw [natDegree_X_pow]; decide)
    · rw [natDegree_C]; decide
  unfold fibrePoly
  constructor
  · apply monic_X_pow_add
    exact lt_of_le_of_lt (natDegree_le_iff_degree_le.mp ht) (by norm_num)
  · rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
    rw [natDegree_X_pow]
    exact lt_of_le_of_lt ht (by decide)

end Algebra

section Fields
variable {K : Type*} [Field K] [CharZero K] {a b x : K}

/-- No coalescence with the ramification values, zeros, or poles. -/
theorem avoid (ha : a ≠ 0) (hb : b ≠ 0) (hs : (a-b)^2 = 1) (hf : Fibre a b x) :
    x ≠ 0 ∧ x ≠ 1 ∧ x ≠ -1 ∧ x ≠ 3 ∧ x ≠ -3 := by
  have hx : x ≠ 0 := by
    intro h
    have hc := (quartic_iff hs).mpr hf
    rw [h] at hc
    norm_num [quartic] at hc
  have hn : num x ≠ 0 := by
    intro h
    have hc := fibre_num hf
    rw [h, mul_zero] at hc
    exact (mul_ne_zero (mul_ne_zero (by norm_num) ha) (pow_ne_zero 3 hx)) hc.symm
  have hd : den x ≠ 0 := by
    intro h
    have hc := fibre_den hf
    rw [h, mul_zero] at hc
    exact (mul_ne_zero (mul_ne_zero (by norm_num) hb) (pow_ne_zero 3 hx)) hc.symm
  refine ⟨hx, ?_, ?_, ?_, ?_⟩
  · intro h; apply hn; simp [num,h]
  · intro h; apply hd; simp [den,h]
  · intro h; apply hd; simp [den,h]
  · intro h; apply hn; simp [num,h]

theorem fibre_iff_ratio (ha : a ≠ 0) (hb : b ≠ 0) (hs : (a-b)^2 = 1) :
    Fibre a b x ↔ den x ≠ 0 ∧ num x / den x = a / b := by
  constructor
  · intro hf
    obtain ⟨_,_,hm,hp,_⟩ := avoid ha hb hs hf
    have hd : den x ≠ 0 := mul_ne_zero (sub_neg_eq_add x 1 ▸ sub_ne_zero.mpr hm)
      (pow_ne_zero 3 (sub_ne_zero.mpr hp))
    refine ⟨hd, (div_eq_div_iff hd hb).mpr ?_⟩
    rw [mul_comm (num x)]
    exact hf
  · rintro ⟨hd, he⟩
    unfold Fibre
    rw [mul_comm b]
    exact (div_eq_div_iff hd hb).mp he

theorem slope_ne (ha : a ≠ 0) (hb : b ≠ 0) (hs : (a-b)^2 = 1) (hf : Fibre a b x) :
    slope a b x ≠ 0 := by
  obtain ⟨_,_,_,hp,hm⟩ := avoid ha hb hs hf
  have hn : x^2 - 9 ≠ 0 := by
    rw [show x^2-9 = (x-3)*(x - -3) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hp) (sub_ne_zero.mpr hm)
  intro h
  have hc := slope_identity a b x
  rw [h, (quartic_iff hs).mpr hf, mul_zero, mul_zero, sub_zero] at hc
  exact (pow_ne_zero 2 hn) hc.symm

theorem fibre_slope_ne {u : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hs : (a-b)^2 = 1) (hf : Fibre a b (u^3)) : 3*u^2*slope a b (u^3) ≠ 0 := by
  have hu : u ≠ 0 := fun h => (avoid ha hb hs hf).1 (by simp [h])
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hu)) (slope_ne ha hb hs hf)

end Fields

section Shifts

variable {K : Type*} [Field K] [CharZero K]

/-- At 2, if v₂(a)=3, take t=4/(x−1). The factor (a−b) is retained. -/
theorem at_two_order_three {a b x : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hs : (a-b)^2 = 1) (hf : Fibre a b x) :
    let t := 4 / (x-1)
    t*(t+4)^3 = 16/((a-b)*a)*(1+t)^3 := by
  have hn := signed_num hs hf
  have hx := sub_ne_zero.mpr (avoid ha hb hs hf).2.1
  have hsg : a-b ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
  dsimp
  field_simp
  unfold num at hn
  linear_combination (-16*(x-1)^3) * hn

open Polynomial

noncomputable def twoPoly (r : K) : K[X] :=
  X * (X + C 4)^3 - C r * (1+X)^3

omit [CharZero K] in
theorem deriv_twoPoly (t r : K) :
    (derivative (twoPoly r)).eval t =
    4*(t+1)*(t+4)^2 - 3*r*(1+t)^2 := by
  simp only [twoPoly, derivative_sub, derivative_mul, derivative_pow, derivative_C,
    derivative_add, derivative_one, derivative_X, eval_add, eval_mul,
    eval_sub, eval_zero, eval_one, eval_C, eval_X, eval_pow]
  norm_num
  ring

theorem at_two_large {a b x : K} (hb : b ≠ 0) (hf : Fibre a b x) :
    let y := (x-1)/4
    y*(y+1)^3 = a/(16*b)*(2*y+1)*(2*y-1)^3 := by
  unfold Fibre num den at hf
  dsimp
  field_simp
  linear_combination 4096 * hf

theorem at_three_nonunit {a b x : K} (hf : Fibre a b x) :
    let y := (x+3)/3
    b*(3*y-4)*y^3 = a*(3*y-2)*(y-2)^3 := by
  unfold Fibre num den at hf
  dsimp
  linear_combination hf / 27

theorem cubic_scale {ρ U : K} (h : ρ^2 = -3) :
    let z := (U-1)/ρ
    z^3 - ρ*z^2 - z = (U^3-1)/ρ^3 := by
  have hn : ρ ≠ 0 := by intro he; simp [he] at h
  dsimp
  field_simp
  linear_combination (-ρ^6*(U^2-U)) * h

/-- When 3 divides a+b take W=3w and t⁴=3.
    Dividing by 27 leaves the leading and constant terms modulo t. -/
theorem at_three_both_units {a b t w y : K} (hw : 8*(a+b) = 3*w) (ht : t^4 = 3) :
    quartic a b (t^3*y) / 27 =
      y^4 - (a-b)*w*t*y^3 + 2*t^2*y^2 - 1 := by
  unfold quartic
  rw [hw, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
  rw [show 3*4 = 4*3 by decide, show 3*3 = 4*2+1 by decide,
    show 3*2 = 4+2 by decide, pow_add t (4*2), pow_add t 4,
    pow_mul t 4, pow_mul t 4, ht]
  ring

omit [CharZero K] in
theorem derivative_fibrePoly (a b u : K) :
    (derivative (fibrePoly a b)).eval u = 3*u^2*slope a b (u^3) := by
  simp only [fibrePoly, derivative_add, derivative_C_mul, derivative_X_pow,
    derivative_C, eval_add, eval_mul, eval_C, eval_zero, eval_pow, eval_X, slope]
  norm_num
  ring

end Shifts

section Distinct
open Polynomial
variable {K : Type*} [Field K]

/-- Factor out one root at a time. This argument uses only the defining
    root-existence property of an algebraically closed field. -/
theorem count_simple_vieta
    (closed : ∀ q : K[X], 0 < q.natDegree → ∃ u, q.eval u = 0)
    (n : ℕ) (p : K[X]) (hm : p.Monic) (hn : p.natDegree = n)
    (simple : ∀ u, p.eval u = 0 → p.derivative.eval u ≠ 0) :
    ∃ S : Finset K, S.card = n ∧ (∑ x ∈ S, x) = -p.nextCoeff ∧ ∀ u, u ∈ S ↔ p.eval u = 0 := by
  classical
  induction n generalizing p with
  | zero =>
    have hp := hm.ne_zero
    refine ⟨∅, rfl, by simp [nextCoeff, hn], ?_⟩
    have hc := eq_C_of_natDegree_eq_zero hn
    have hne : p.coeff 0 ≠ 0 := by
      intro h
      apply hp
      exact hc.trans (by rw [h, map_zero])
    intro u
    rw [hc, eval_C]
    exact iff_of_false (Finset.not_mem_empty u) hne
  | succ n ih =>
    have hp := hm.ne_zero
    obtain ⟨t, ht⟩ := closed p (by rw [hn]; exact Nat.succ_pos n)
    obtain ⟨q, hq⟩ := (dvd_iff_isRoot.mpr ht : X-C t ∣ p)
    have hq0 : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hp : (X-C t)*q ≠ 0)
    have ht0 : X-C t ≠ 0 := left_ne_zero_of_mul (hq ▸ hp : (X-C t)*q ≠ 0)
    have hd : q.natDegree = n := by
      rw [hq, natDegree_mul ht0 hq0, natDegree_X_sub_C] at hn
      omega
    have eval (u : K) : p.eval u = (u-t)*q.eval u := by
      rw [hq, eval_mul, eval_sub, eval_X, eval_C]
    have deval (u : K) : p.derivative.eval u =
        q.eval u + (u-t)*q.derivative.eval u := by
      rw [hq, derivative_mul, derivative_sub, derivative_X, derivative_C]
      simp
    have qs : ∀ u, q.eval u = 0 → q.derivative.eval u ≠ 0 := by
      intro u hu hdu
      apply simple u (by rw [eval, hu, mul_zero])
      rw [deval, hu, hdu, mul_zero, add_zero]
    have hmq : q.Monic := (monic_X_sub_C t).of_mul_monic_left (hq ▸ hm)
    obtain ⟨S, card, vsum, iffS⟩ := ih q hmq hd qs
    have htS : t ∉ S := by
      intro h
      apply simple t ht
      rw [deval, (iffS t).mp h, sub_self, zero_mul, add_zero]
    refine ⟨insert t S, by rw [Finset.card_insert_of_not_mem htS, card], ?_, ?_⟩
    · rw [Finset.sum_insert htS, vsum, hq, (monic_X_sub_C t).nextCoeff_mul hmq,
        nextCoeff_X_sub_C]
      ring
    intro u
    rw [Finset.mem_insert, iffS, eval, mul_eq_zero, sub_eq_zero]

theorem twelve_points [CharZero K]
    (closed : ∀ q : K[X], 0 < q.natDegree → ∃ u, q.eval u = 0)
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (hs : (a-b)^2 = 1) :
    ∃ S : Finset K, S.card = 12 ∧ ∀ u, u ∈ S ↔ Fibre a b (u^3) := by
  obtain ⟨hm,hd⟩ := fibrePoly_spec a b
  have simple (u : K) (hu : (fibrePoly a b).eval u = 0) :
      (fibrePoly a b).derivative.eval u ≠ 0 := by
    rw [eval_fibrePoly, quartic_iff hs] at hu
    rw [derivative_fibrePoly]
    exact fibre_slope_ne ha hb hs hu
  obtain ⟨S,cn,_,mem⟩ := count_simple_vieta closed 12 (fibrePoly a b) hm hd simple
  exact ⟨S,cn,fun u => by rw [mem, eval_fibrePoly, quartic_iff hs]⟩

end Distinct
end Twelve.Cover
