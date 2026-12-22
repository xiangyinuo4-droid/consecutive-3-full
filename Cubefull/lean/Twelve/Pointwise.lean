import Twelve.IntegralFlags
import Twelve.Paired

/-!
Relate the quartic comparison to individual nonrational marks.
A local maximum here may be a supremum. We only use upper bounds
on all available trials and never select a maximizing weight.
-/
namespace Twelve.Paper
noncomputable section
open Finset Real
variable {p : ℕ} {K J : Type} [Field K] [CharZero K] [CommRing J]
  {ν : LocalOrder K} {f : Form}

/-- The standard chart exists at any positive-order root. The spectral
rule takes the certified identity basis at the actual loss of ds. -/
structure FarChart (R : Rules p ν J) (x : K) (cap : ℝ) where
  U : K
  zeta : K
  s : K
  dU : K
  dz : K
  ds : K
  positive : x ≠ 0 ∧ 0 < ν.v x
  hu : U^3 = x
  hz : zeta^2 + zeta + 1 = 0
  hs : s*(1-U) = zeta-zeta^2*U
  iu : R.A.bracket U dU ∈ R.A.I
  iz : R.A.bracket zeta dz ∈ R.A.I
  isInt : R.A.bracket s ds ∈ R.A.I
  slotsFor : (FlagBasis.target false 2).Coordinates ν U zeta s (1-U) 0 0 →
    Paired.Input (Paired.loss ν ds) cap

namespace FarChart
variable {R : Rules p ν J} {x : K} {cap : ℝ} (F : FarChart R x cap)

/-- Construct the input for the actual loss without any derivative bound on x. -/
def slots : Paired.Input (Paired.loss ν F.ds) cap :=
  F.slotsFor (FlagBasis.standard F.positive.1 F.positive.2 F.hu F.hz F.hs)

omit [CharZero K] in
theorem actual : joint (Paired.loss ν F.ds) ≤ cap :=
  F.slots.bound le_rfl

/-- The numerical substitution has a separate integrality hypothesis.
The example x²=3 in BridgeAudit tests precisely this distinction. -/
theorem loss_le_of_integral {t : ℝ} (hp : p = 3) (hx : ν.Holds x t)
    (hd : ∃ dx, R.A.bracket x dx ∈ R.A.I ∧ ν.Deep dx 0) :
    Paired.loss ν F.ds ≤ 1/2 + 2*t/3 := by
  obtain ⟨dx,ix,dd⟩ := hd
  have h3 : ν.v 3 = 1 := by rw [R.v3,if_pos hp]
  have ht : 0 < t := hx.2 ▸ F.positive.2
  have h := R.A.chart_from_x h3 F.hz F.iz F.hu hx ht ix dd F.iu F.hs F.isInt
  rw [show (-1:ℝ)/2-2*t/3 = -(1/2+2*t/3) by ring] at h
  exact Paired.loss_le (by linarith) h

include F in
theorem bound_of_integral {t : ℝ} (hp : p = 3) (hx : ν.Holds x t)
    (hd : ∃ dx, R.A.bracket x dx ∈ R.A.I ∧ ν.Deep dx 0) :
    joint (1/2+2*t/3) ≤ cap :=
  F.slots.bound (F.loss_le_of_integral hp hx hd)
end FarChart

/-- One mark per test bundle. The choice of center is existential.
The isolated spectral inequality takes one of six integer flag bases
and the same weight throughout [1,4). The common factor is counted once. -/
structure Tests (R : Rules p ν J) (f : Form) (x : K) (cap : ℝ) where
  U : K
  zeta : K
  hu : U^3 = x
  hz : zeta^2 + zeta + 1 = 0
  isolated : ∀ (j : Bool) (k : Fin 3) e c d w I,
    (FlagBasis.target j k).Eligible R U zeta e c d → FlagBasis.Common ν U zeta e →
    0 ≤ c → d ≤ c → 0 ≤ w → WeightedIntegral (envelope c d w) 1 4 I →
    I - (FlagBasis.target j k).height*w ≤ 3/2*(cap-e)
  unramified : p ≠ 3 → ν.Holds x 0 → ν.Holds (f.slope x) 0 →
    ∃ k, (FlagBasis.target false k).Eligible R U zeta 0 0 0
  integral : ∀ j, p ≠ 3 → ν.Holds (signed j x) 0 → ν.Holds (signed j x-1) 0 →
    (∃ l, R.valid (signed j x-1) l ∧ ν.Deep l 0) →
    ∃ k, (FlagBasis.target false k).Eligible R U zeta 0 0 0
  signedUnit : ∀ j c d, p ≠ 3 → ν.Holds (signed j x) 0 →
    ν.Holds (signed j x-1) c →
    (∃ l, R.valid (signed j x-1) l ∧ ν.Deep l (d-c)) →
    0 < c → d ≤ c →
    ∃ k, (FlagBasis.target j k).Eligible R U zeta 0 c d
  short : ∀ m, p = 3 → ν.Holds x 0 → ν.Holds (f.slope x) 0 →
    ν.Holds (x-1) m → 3 ≤ m →
    ∃ k, (FlagBasis.target false k).Eligible R U zeta (1/2) (m-3/2) (m-5/2)
  nonunit : p = 3 → x ≠ 0 → 0 < ν.v x →
    ∃ F : FarChart R x cap, F.U = U ∧ F.zeta = zeta

omit [CharZero K] in
theorem Tests.from_chart {R : Rules p ν J} {x : K} {cap : ℝ}
    (t : Tests R f x cap) {j : Bool} {e c d w I : ℝ}
    (h : ∃ k, (FlagBasis.target j k).Eligible R t.U t.zeta e c d)
    (hc : 0 ≤ c) (hd : d ≤ c) (hw : 0 ≤ w)
    (hi : WeightedIntegral (envelope c d w) 1 4 I) :
    I - flagPrice j*w ≤ 3/2*(cap-e) := by
  obtain ⟨k,hk⟩ := h
  have h' := t.isolated j k _ _ _ _ _ hk (hk.common hc) hc hd hw hi
  rw [FlagBasis.target_height] at h'
  exact h'

omit [CharZero K] in
theorem Tests.zero {R : Rules p ν J} {x : K} {cap : ℝ}
    (t : Tests R f x cap)
    (h : ∃ k, (FlagBasis.target false k).Eligible R t.U t.zeta 0 0 0) :
    0 ≤ cap := by
  have hi : WeightedIntegral (envelope 0 0 0) 1 4 0 := by
    have he : envelope 0 0 0 = fun _ => 0 := by funext y; simp [envelope]
    rw [he]
    simpa using Paired.interval 0 1 4
  have h' := t.from_chart h le_rfl le_rfl le_rfl hi
  linarith only [h']

theorem Tests.bound {R : Rules p ν J} {x : K} {z cap : ℝ}
    (t : Tests R f x cap) (e : Earn R f x z) : z ≤ cap := by
  cases e with
  | simple hp hx hs => exact t.zero (t.unramified hp hx hs)
  | neutral j hp hx hu hd => exact t.zero (t.integral j hp hx hu hd)
  | flag j hp hx hc hd hw =>
    obtain ⟨a,b,c,d⟩ := hw
    have pos := a.trans_le (b.trans c)
    have h := t.from_chart (t.signedUnit j _ _ hp hx hc hd pos c)
      pos.le c a.le (gain_integral (flagPrice j) a b c d)
    linarith only [h]
  | near hp hx hs hc hm hw =>
    obtain ⟨a,b,c,d⟩ := hw
    have h := t.from_chart (t.short _ hp hx hs hc hm)
      (by linarith) c a.le (gain_integral S₀ a b c d)
    change _ - S₀ * _ ≤ _ at h
    linarith only [h]
  | @far d hp hx ht hd =>
    obtain ⟨F,_,_⟩ := t.nonunit hp hx.1 (hx.2.symm ▸ ht)
    exact F.bound_of_integral hp hx hd

/-- One place in a common splitting field. Indexing of the four local
roots can differ at every place. -/
structure Place (p : ℕ) (f : Form) where
  F : Type
  D : Type
  [fieldF : Field F]
  [charF : CharZero F]
  [ringD : CommRing D]
  ord : LocalOrder F
  coeff : Coefficients p ord D
  roots : Fin 4 → F
  inj : Function.Injective roots
  vanishes : ∀ i, f.eval (roots i) = 0
  sum : ∑ i, roots i = -(f.a:F)
  reindex : Equiv.Perm Marks
  cap : Marks → ℝ
  tests : ∀ i, Tests coeff.rules f (roots (reindex i).1) (cap i)

attribute [local instance] Place.fieldF Place.charF Place.ringD

theorem Place.bound (v : Place p f) {b : ℝ} (h : Pass f p b) :
    12*b ≤ ∑ i, v.cap i := by
  obtain ⟨e,he,hl⟩ := h v.F v.D v.ord v.coeff.rules v.roots v.inj v.vanishes v.sum
  have l : ∑ i : Marks, e (v.reindex i).1 ≤ ∑ i, v.cap i :=
    sum_le_sum fun i _ => (v.tests i).bound (he _)
  have hperm := Equiv.sum_comp v.reindex (fun i : Marks => e i.1)
  rw [hperm, Fintype.sum_prod_type] at l
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum] at l
  norm_num at l
  linarith only [hl,l]

structure Places (p : ℕ) (f : Form) where
  n : ℕ
  places : Fin n → Place p f
  weight : Fin n → ℝ
  pos : ∀ j, 0 ≤ weight j
  total : ∑ j, weight j = 1

def Places.value (d : Places p f) (i : Marks) :=
  (∑ j, d.weight j * (d.places j).cap i) * log p

theorem Places.bound (d : Places p f) {b : ℝ} (hp : Nat.Prime p) (h : Pass f p b) :
    12 * (b * log p) ≤ ∑ i, d.value i := by
  unfold value
  rw [← sum_mul,← mul_assoc,sum_comm]
  apply mul_le_mul_of_nonneg_right _ (log_nonneg (by exact_mod_cast hp.one_le))
  calc
    _ = ∑ j, d.weight j * (12*b) := by rw [← sum_mul,d.total,one_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro j _
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ((d.places j).bound h) (d.pos j)
end
end Twelve.Paper
