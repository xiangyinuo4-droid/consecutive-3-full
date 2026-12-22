import Twelve.Representatives
import Mathlib.Tactic.FinCases

/-! Integer row bases for the order-two profile in [S, §2.1].
Each flag is one matrix for the whole test, including weight zero. -/
namespace Twelve.Paper
noncomputable section
open Real

structure FlagBasis where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  unimodular : a*d-b*c = 1 ∨ a*d-b*c = -1

namespace FlagBasis
/-- Rows corresponding to the centers (-1)^j ζ^k. The two coordinate
orders are short 2 (identity) and short 0 (exchange). -/
def target : Bool → Fin 3 → FlagBasis
  | false, 0 => ⟨0,1,1,0,by decide⟩
  | false, 1 => ⟨1,-1,0,1,by decide⟩
  | false, 2 => ⟨1,0,0,1,by decide⟩
  | true, 0 => ⟨2,-1,1,0,by decide⟩
  | true, 1 => ⟨1,1,0,1,by decide⟩
  | true, 2 => ⟨1,-2,0,1,by decide⟩

def normForm (B : FlagBasis) : ℤ := B.a^2 + B.a*B.b + B.b^2

/-- Logarithm of the Gram norm for a primitive integral first row. -/
def height (B : FlagBasis) : ℝ :=
  log (2 * (B.normForm : ℝ) / Real.sqrt 3) / 2

theorem target_norm (j : Bool) (k : Fin 3) :
    (target j k).normForm = if j then 3 else 1 := by
  cases j <;> fin_cases k <;> decide

theorem target_height (j : Bool) (k : Fin 3) :
    (target j k).height = flagPrice j := by
  unfold height
  rw [target_norm]
  cases j
  · simp only [Bool.false_eq_true,if_false,Int.cast_one,mul_one,flagPrice,S₀]
    rw [log_div (by norm_num) (by positivity), log_sqrt (by norm_num)]
    ring
  · simp only [if_true,flagPrice,S₁]
    push_cast
    rw [log_div (by norm_num) (by positivity), log_sqrt (by norm_num),
        log_mul (by norm_num) (by norm_num)]
    ring

variable {K J : Type} [Field K] [CommRing J] {ν : LocalOrder K} {p : ℕ}

/-- The original row equals a scalar times α+sβ. Its common factor has
order e, which is allowed to be 1/2 at the prime three. -/
structure Coordinates (B : FlagBasis) (ν : LocalOrder K) (U ζ s scale : K) (e t : ℝ) : Prop where
  factor : ν.Holds scale e
  depth : ν.Deep s t
  first : 1-U = scale*((B.a : K)+s*B.c)
  second : ζ-ζ^2*U = scale*((B.b : K)+s*B.d)

/-- A valid logarithmic representative gives a meaningful derivative depth
when d ≤ t. The error after multiplication by s has order at least t. -/
def Eligible (B : FlagBasis) (R : Rules p ν J) (U ζ : K) (e t d : ℝ) : Prop :=
  ∃ s scale, B.Coordinates ν U ζ s scale e t ∧
    (s = 0 ∨ ∃ l, R.valid s l ∧ ν.Deep (s*l) d)

/-- Common factor order of the original row, also when one entry vanishes. -/
def Common (ν : LocalOrder K) (U ζ : K) (e : ℝ) : Prop :=
  ∀ h, (ν.Deep (1-U) h ∧ ν.Deep (ζ-ζ^2*U) h) ↔ h ≤ e

private theorem intDepth (ν : LocalOrder K) (n : ℤ) : ν.Deep (n : K) 0 := by
  cases n with
  | ofNat n => simpa using ν.nat_integral n
  | negSucc n => simpa using Jet.deep_neg (ν.nat_integral (n+1))

/-- The integral inverse recovers ±scale as a linear combination of the
two entries. This is where the determinant hypothesis is used. -/
theorem Coordinates.common {B : FlagBasis} {U ζ s scale : K} {e t : ℝ}
    (C : B.Coordinates ν U ζ s scale e t) (ht : 0 ≤ t) :
    Common ν U ζ e := by
  have coeff : ∀ (x : K) (n : ℤ) (h : ℝ), ν.Deep x h → ν.Deep (x*n) h := by
    intro x n h hx
    simpa using ν.deep_mul hx (intDepth ν n)
  intro h
  constructor
  · rintro ⟨hx, hy⟩
    have comb := ν.lower_add (coeff _ B.d _ hx) (Jet.deep_neg (coeff _ B.c _ hy))
    have eq : (1-U)*B.d + -((ζ-ζ^2*U)*B.c) = scale*((B.a*B.d-B.b*B.c : ℤ) : K) := by
      rw [C.first,C.second]
      push_cast
      ring
    rw [eq] at comb
    have hs : ν.Deep scale h := by
      rcases B.unimodular with pos|neg
      · simpa [pos] using comb
      · simpa [neg] using Jet.deep_neg comb
    simpa only [C.factor.2] using hs.resolve_left C.factor.1
  · intro le
    have aux : ∀ a c : ℤ, ν.Deep (scale*((a:K)+s*c)) h := by
      intro a c
      have z := ν.lower_add (intDepth ν a) (coeff s c 0 (ν.deepen C.depth ht))
      exact ν.deepen (ν.deep_mul (ν.lo C.factor) z) (by simpa using le)
    rw [C.first,C.second]
    exact ⟨aux _ _,aux _ _⟩

theorem Eligible.common {B : FlagBasis} {R : Rules p ν J}
    {U ζ : K} {e t d : ℝ} (H : B.Eligible R U ζ e t d) (ht : 0 ≤ t) :
    Common ν U ζ e := by
  obtain ⟨s,scale,C,_⟩ := H
  exact C.common ht

/-- Multiplication by the chart parameter preserves a derivative test at
every depth d ≤ t, including positive d. -/
theorem depth_iff {s l L : K} {t d : ℝ} (hs : ν.Deep s t)
    (err : ν.Deep (L-l) 0) (hd : d ≤ t) :
    ν.Deep (s*l) d ↔ ν.Deep (s*L) d := by
  have E := ν.deepen (ν.deep_mul hs err) (show d ≤ t+0 by simpa using hd)
  constructor
  · intro h
    convert ν.lower_add h E using 1
    ring
  · intro h
    convert ν.lower_add h (Jet.deep_neg E) using 1
    ring

/-- For a nonunit x = U³ the identity basis works at the actual loss.
No coefficient of x enters this proof. -/
theorem standard {U ζ x s : K} (hx : x ≠ 0) (ht : 0 < ν.v x)
    (hu : U^3 = x) (hz : ζ^2+ζ+1 = 0) (hs : s*(1-U) = ζ-ζ^2*U) :
    (target false 2).Coordinates ν U ζ s (1-U) 0 0 := by
  have un : U ≠ 0 := by
    intro h
    apply hx
    rw [← hu,h]
    norm_num
  have up := ν.power un 3
  rw [hu] at up
  push_cast at up
  have pos : 0 < ν.v U := by linarith
  have h1 : ν.Holds (1-U) 0 := by
    rw [sub_eq_add_neg]
    simpa only [ν.unitOrder] using ν.add_small one_ne_zero (neg_ne_zero.mpr un)
      (by rw [ν.unitOrder,ν.neg]; exact pos)
  have z3 : ζ^3 = 1 := by linear_combination (ζ-1)*hz
  have zn : ζ ≠ 0 := by intro h; rw [h] at z3; norm_num at z3
  have zv := ν.power zn 3
  rw [z3,ν.unitOrder] at zv
  push_cast at zv
  have z0 : ν.Holds ζ 0 := ⟨zn, by linarith⟩
  have hnum : ν.Deep ((1-U)*s) 0 := by
    rw [mul_comm,hs,sub_eq_add_neg]
    exact ν.lower_add (ν.lo z0) (Jet.deep_neg
      (ν.deepen (ν.deep_mul (ν.lo (ν.holds_pow z0 2)) (show ν.Deep U 0 from Or.inr pos.le))
        (by norm_num)))
  refine ⟨h1,by simpa using ν.cancel_error h1 hnum,?_,?_⟩
  · norm_num [target]
  · simpa [target,mul_comm] using hs.symm

end FlagBasis
end
end Twelve.Paper
