import Twelve.LocalOrders

/-!
First-order algebra for the local coefficient calculation. This is an
abstract argument in a square-zero extension: a concrete Fontaine ring,
its integral lattice and its chosen brackets are not constructed here.
-/
namespace Twelve

/-- First-order thickening with an integral subring. The zero element of
the residue field is treated separately by LocalOrder.Deep. -/
structure Jet {K : Type*} [Field K] (ν : LocalOrder K) (J : Type*) [CommRing J] where
  proj : J →+* K
  lift : K →+* J
  e : K →+ J
  I : Subring J
  proj_lift : ∀ t, proj (lift t) = t
  proj_e : ∀ t, proj (e t) = 0
  e_mul : ∀ t r, e t * r = e (t * proj r)
  inj : Function.Injective e
  detect : ∀ {t}, e t ∈ I → ν.Deep t 0

namespace Jet

variable {K J : Type*} [Field K] [CommRing J] {ν : LocalOrder K} (A : Jet ν J)

def bracket (x dx : K) : J := A.lift x - A.e dx

theorem project (x dx : K) : A.proj (A.bracket x dx) = x := by
  simp [bracket, A.proj_lift, A.proj_e]

theorem square_zero (x y : K) : A.e x * A.e y = 0 := by
  rw [A.e_mul, A.proj_e, mul_zero, map_zero]

theorem add (x dx y dy : K) :
    A.bracket x dx + A.bracket y dy = A.bracket (x+y) (dx+dy) := by
  simp only [bracket, map_add]
  ring

theorem mul (x dx y dy : K) :
    A.bracket x dx * A.bracket y dy = A.bracket (x*y) (dx*y+dy*x) := by
  unfold bracket
  rw [map_mul, map_add, sub_mul, mul_sub, mul_sub, A.square_zero,
    mul_comm (A.lift x) (A.e dy), A.e_mul, A.e_mul, A.proj_lift, A.proj_lift]
  ring

/-- Exactly multiplicative compatibility for the three chosen brackets
implies the product rule, without global additivity of the coefficients. -/
theorem product_rule {x dx y dy dxy : K}
    (h : A.bracket (x*y) dxy = A.bracket x dx * A.bracket y dy) :
    dxy = dx*y + dy*x := by
  rw [A.mul] at h
  exact A.inj (sub_right_inj.mp h)

theorem difference {x dx dx' : K} (h : A.bracket x dx ∈ A.I)
    (h' : A.bracket x dx' ∈ A.I) : ν.Deep (dx-dx') 0 := by
  apply A.detect
  rw [map_sub, show A.e dx - A.e dx' = A.bracket x dx' - A.bracket x dx by unfold bracket; ring]
  exact A.I.sub_mem h' h

theorem additive_error {x dx y dy dsum : K}
    (h : A.bracket x dx ∈ A.I) (k : A.bracket y dy ∈ A.I)
    (l : A.bracket (x+y) dsum ∈ A.I) : ν.Deep (dsum - (dx+dy)) 0 :=
  A.difference l (by rw [← A.add]; exact A.I.add_mem h k)

open Polynomial

/-- Taylor's formula in the square-zero extension. -/
theorem taylor (f : K[X]) (x dx : K) :
    f.eval₂ A.lift (A.bracket x dx) =
      A.bracket (f.eval x) ((derivative f).eval x * dx) := by
  induction f using Polynomial.induction_on with
  | C a =>
    rw [eval₂_C, eval_C, derivative_C, eval_zero, zero_mul]
    simp [bracket]
  | add f g hf hg =>
    rw [eval₂_add, hf, hg, A.add, eval_add, derivative_add, eval_add, add_mul]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, eval₂_mul, ih, eval₂_X, A.mul,
      derivative_mul (g:=X), derivative_X, eval_add]
    simp only [eval_one, eval_mul, eval_X]
    congr 1
    ring

/-- For a root of a polynomial with integrally evaluated bracket, the
derivative times the first-order coefficient is integral. -/
theorem polynomial_rule {f : K[X]} {x dx : K} (h : f.eval x = 0)
    (hi : f.eval₂ A.lift (A.bracket x dx) ∈ A.I) :
    ν.Deep ((derivative f).eval x * dx) 0 := by
  rw [A.taylor, h, bracket, map_zero, zero_sub] at hi
  exact A.detect (by simpa using A.I.neg_mem hi)

/-- Integral lifted coefficients and an integral bracket suffice. -/
theorem polynomial_rule_of_coeff {f : K[X]} {x dx : K} (h : f.eval x = 0)
    (hc : ∀ i, A.lift (f.coeff i) ∈ A.I) (hx : A.bracket x dx ∈ A.I) :
    ν.Deep ((derivative f).eval x * dx) 0 := by
  apply A.polynomial_rule h
  rw [eval₂_eq_sum_range]
  exact A.I.sum_mem (fun i _ => A.I.mul_mem (hc i) (A.I.pow_mem hx i))

theorem two_poly_integral {c t dt : K} (hc : A.lift c ∈ A.I)
    (ht : A.bracket t dt ∈ A.I) :
    (Cover.twoPoly c).eval₂ A.lift (A.bracket t dt) ∈ A.I := by
  simp only [Cover.twoPoly, eval₂_sub, eval₂_mul, eval₂_X, eval₂_pow, eval₂_add,
    eval₂_C, eval₂_one, eval₂_ofNat, map_ofNat]
  have h4 : (4:J) ∈ A.I := by
    rw [show (4:J) = (1+1)+(1+1) by ring]
    exact A.I.add_mem (A.I.add_mem A.I.one_mem A.I.one_mem)
      (A.I.add_mem A.I.one_mem A.I.one_mem)
  exact A.I.sub_mem (A.I.mul_mem ht (A.I.pow_mem (A.I.add_mem ht h4) 3))
    (A.I.mul_mem hc (A.I.pow_mem (A.I.add_mem A.I.one_mem ht) 3))

/-- Specialization at 2: once the rational coefficient has integral lift
and the root has an integral bracket, the derivative congruence and both
lower bounds follow. The signed factor (a-b) is retained. -/
theorem two_from_jet [CharZero K] {a b x dt : K}
    (hv : ν.v 2 = 1) (ha : ν.Holds a 3) (hb : b ≠ 0)
    (hs : (a-b)^2 = 1) (hf : Cover.Fibre a b x)
    (hc : A.lift (16 / ((a-b)*a)) ∈ A.I)
    (ht : A.bracket (4 / (x-1)) dt ∈ A.I) :
    ν.Deep dt (-1) ∧ ν.Deep (dt / (4 / (x-1))) (-5/4) := by
  apply ν.two_bound hv ha hb hs hf
  refine A.polynomial_rule ?_ (A.two_poly_integral hc ht)
  simp only [Cover.twoPoly, eval_sub, eval_mul, eval_X, eval_pow, eval_add, eval_C, eval_one]
  exact sub_eq_zero.mpr (Cover.at_two_order_three ha.1 hb hs hf)

/-- Multivariate polynomial expressions. Scalars may be negative, so
addition and multiplication suffice. No quotient by syntactic equality
is needed for a statement about every expression. -/
inductive Expr (K ι : Type*) where
  | scalar (a : K)
  | var (i : ι)
  | plus (f g : Expr K ι)
  | times (f g : Expr K ι)

variable {ι : Type*}

def Expr.eval (x : ι → K) : Expr K ι → K
  | .scalar a => a
  | .var i => x i
  | .plus f g => f.eval x + g.eval x
  | .times f g => f.eval x * g.eval x

def Expr.diff [DecidableEq ι] (x : ι → K) (i : ι) : Expr K ι → K
  | .scalar _ => 0
  | .var j => if i = j then 1 else 0
  | .plus f g => f.diff x i + g.diff x i
  | .times f g => f.diff x i * g.eval x + g.diff x i * f.eval x

def integralCoeffs : Expr K ι → Prop
  | .scalar a => A.lift a ∈ A.I
  | .var _ => True
  | .plus f g => integralCoeffs f ∧ integralCoeffs g
  | .times f g => integralCoeffs f ∧ integralCoeffs g

variable [Fintype ι] [DecidableEq ι]

theorem expression_integral {x dx : ι → K} (f : Expr K ι)
    (hc : A.integralCoeffs f) (hx : ∀ i, A.bracket (x i) (dx i) ∈ A.I) :
    A.bracket (f.eval x) (∑ i, f.diff x i * dx i) ∈ A.I := by
  induction f with
  | scalar a => simpa [Expr.eval, Expr.diff, bracket, integralCoeffs] using hc
  | var j => simpa [Expr.eval, Expr.diff, ite_mul] using hx j
  | plus f g hf hg =>
    simp only [Expr.eval, Expr.diff, add_mul, Finset.sum_add_distrib, ← A.add]
    exact A.I.add_mem (hf hc.1) (hg hc.2)
  | times f g hf hg =>
    have h := A.I.mul_mem (hf hc.1) (hg hc.2)
    rw [A.mul] at h
    simp only [Expr.eval, Expr.diff, add_mul, Finset.sum_add_distrib]
    simp only [Finset.sum_mul] at h
    convert h using 2
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      ring
    · apply Finset.sum_congr rfl
      intro i _
      ring

/-- The polynomial congruence, for arbitrary finite arity, follows
from ring operations and infinitesimal integrality detection. -/
theorem multivariate_rule {x dx : ι → K} (f : Expr K ι)
    (hc : A.integralCoeffs f) (hx : ∀ i, A.bracket (x i) (dx i) ∈ A.I)
    (h : f.eval x = 0) :
    ν.Deep (∑ i, f.diff x i * dx i) 0 := by
  have hl := A.expression_integral f hc hx
  rw [h, bracket, map_zero, zero_sub] at hl
  exact A.detect (by simpa using A.I.neg_mem hl)

end Jet
end Twelve
