import Twelve.Reduction
import Twelve.Chart
import Twelve.Ordinary

/-! Generic comparison on a monic integral quartic. No parameters of the
Diophantine problem appear in the analytic input. See the paper for the
derivation of this input, which is a hypothesis of the Lean theorem. -/
namespace Twelve.Paper
noncomputable section
open Finset Real
variable {K J : Type} [Field K] [CharZero K] [CommRing J]

inductive RatElt : K → Prop where
  | nat (n : ℕ) : RatElt (n : K)
  | add {x y : K} : RatElt x → RatElt y → RatElt (x+y)
  | sub {x y : K} : RatElt x → RatElt y → RatElt (x-y)
  | mul {x y : K} : RatElt x → RatElt y → RatElt (x*y)
  | div {x y : K} : RatElt x → RatElt y → RatElt (x/y)

/-- The logarithmic coefficient is specified modulo integral elements.
A compatible representative for q can be chosen last. -/
structure Rules (p : ℕ) (ν : LocalOrder K) (J : Type) [CommRing J] where
  A : Jet ν J
  valid : K → K → Prop
  one : valid 1 0
  vp : ∀ n : ℕ, 0 < n → ν.Holds n (n.factorization p)
  v2 : ν.v 2 = if p = 2 then 1 else 0
  v3 : ν.v 3 = if p = 3 then 1 else 0
  choose : ∀ {x}, x ≠ 0 → ∃ l, valid x l
  integral : ∀ {x l}, valid x l → ν.Deep x 0 → A.lb x l ∈ A.I
  rat : ∀ {x}, RatElt x → ν.Deep x 0 → A.lift x ∈ A.I
  four : ∀ {x l d}, valid x l → ν.Deep l d → d ≤ 0 →
    (∃ z, valid (4*x) z ∧ ν.Deep z d) ∧ (∃ z, valid (4/x) z ∧ ν.Deep z d)
  compatible : ∀ {q h k f g lh lk lf lg}, RatElt q → q ≠ 0 →
    valid h lh → valid k lk → valid f lf → valid g lg →
    q*h*k^3 = f*g^3 → ∃ lq, ν.Deep lq (if ν.v q = 0 then 0 else -1) ∧
      A.lb q lq * A.lb h lh * A.lb k lk ^ 3 = A.lb f lf * A.lb g lg ^ 3

variable {p : ℕ} {ν : LocalOrder K}
def signed (j : Bool) (x : K) : K := if j then -x else x

structure Form where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def Form.eval (f : Form) (x : K) : K :=
  x^4 + (f.a:K)*x^3 + (f.b:K)*x^2 + (f.c:K)*x + (f.d:K)
def Form.slope (f : Form) (x : K) : K :=
  4*x^3 + 3*(f.a:K)*x^2 + 2*(f.b:K)*x + (f.c:K)

def Window (c d w : ℝ) : Prop := 0 < w ∧ w ≤ d ∧ d ≤ c ∧ d ≤ 4*w

/-- Tests common to the three cube roots of x. The finite height
correction is counted once. An Earn proof supplies one admissible test. -/
inductive Earn (R : Rules p ν J) (f : Form) (x : K) : ℝ → Prop where
  | simple (hp : p ≠ 3) (hx : ν.Holds x 0) (hs : ν.Holds (f.slope x) 0) :
      Earn R f x 0
  | neutral (j : Bool) (hp : p ≠ 3) (hx : ν.Holds (signed j x) 0)
      (hu : ν.Holds (signed j x - 1) 0)
      (hd : ∃ l, R.valid (signed j x - 1) l ∧ ν.Deep l 0) : Earn R f x 0
  | flag (j : Bool) {c d w : ℝ} (hp : p ≠ 3) (hx : ν.Holds (signed j x) 0)
      (hc : ν.Holds (signed j x - 1) c)
      (hd : ∃ l, R.valid (signed j x - 1) l ∧ ν.Deep l (d-c))
      (hw : Window c d w) : Earn R f x (gain (flagPrice j) c d w)
  | near {m w : ℝ} (hp : p = 3) (hx : ν.Holds x 0)
      (hs : ν.Holds (f.slope x) 0) (hc : ν.Holds (x-1) m) (hm : 3 ≤ m)
      (hw : Window (m-3/2) (m-5/2) w) :
      Earn R f x (gain S₀ (m-3/2) (m-5/2) w + 1/2)
  | far {t : ℝ} (hp : p = 3) (hx : ν.Holds x t) (ht : 0 < t)
      (hd : ∃ dx, R.A.bracket x dx ∈ R.A.I ∧ ν.Deep dx 0) :
      Earn R f x (joint (1/2 + 2*t/3))

/-- Local evidence is uniform over the valuation, lift and enumeration. -/
def Pass (f : Form) (p : ℕ) (score : ℝ) : Prop :=
  ∀ (K J : Type) [Field K] [CharZero K] [CommRing J]
    (ν : LocalOrder K) (R : Rules p ν J) (x : Fin 4 → K),
    Function.Injective x → (∀ i, f.eval (x i) = 0) → ∑ i, x i = -(f.a:K) →
    ∃ e : Fin 4 → ℝ, (∀ i, Earn R f (x i) (e i)) ∧ 4*score ≤ ∑ i, e i

/-- Normalized quartic comparison. A paper lemma, not a Lean proof of
the two underlying analytic preprints. Score zero off the support must
also be justified. -/
def QuarticComparison : Prop :=
  ∀ (f : Form) (u : Fin 4 → ℂ), Function.Injective (fun i => (u i)^3) →
    (∀ i, f.eval ((u i)^3) = 0) → (∀ i, u i ≠ 0) → Cover.AllNonreal u →
    ∀ (s : Finset ℕ) (b : ℕ → ℝ), (∀ p ∈ s, Nat.Prime p) →
      (∀ p, Nat.Prime p → Pass f p (if p ∈ s then b p else 0)) →
      ∑ p ∈ s, b p * log p ≤ archMean u + phiX

end
end Twelve.Paper
