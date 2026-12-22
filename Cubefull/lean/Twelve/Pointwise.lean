import Twelve.Representatives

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

/-- First-order input for the integral chart with v(U)>0.
The paired estimate is stated before division by the total mass. -/
structure FarChart (R : Rules p ν J) (x : K) (cap : ℝ) where
  U : K
  zeta : K
  s : K
  dU : K
  dz : K
  ds : K
  hu : U^3 = x
  hz : zeta^2 + zeta + 1 = 0
  hs : s*(1-U) = zeta-zeta^2*U
  iu : R.A.bracket U dU ∈ R.A.I
  iz : R.A.bracket zeta dz ∈ R.A.I
  isInt : R.A.bracket s ds ∈ R.A.I
  pair : ∀ l : ℝ, 0 ≤ l → ν.Deep ds (-l) →
    1/4 * min 0 ((2-4*l)/3) - 5/12*l ≤ 3/2*cap

/-- Local consequences of the two-layer tests and the coordinate changes.
'cap' includes the finite common-factor correction. -/
structure Tests (R : Rules p ν J) (f : Form) (x : K) (cap : ℝ) : Prop where
  unramified : p ≠ 3 → ν.Holds x 0 → ν.Holds (f.slope x) 0 → 0 ≤ cap
  integral : ∀ j, p ≠ 3 → ν.Holds (signed j x) 0 → ν.Holds (signed j x-1) 0 →
    (∃ l, R.valid (signed j x-1) l ∧ ν.Deep l 0) → 0 ≤ cap
  signedUnit : ∀ j c d w I, p ≠ 3 → ν.Holds (signed j x) 0 →
    ν.Holds (signed j x-1) c →
    (∃ l, R.valid (signed j x-1) l ∧ ν.Deep l (d-c)) →
    0 < c → d ≤ c → 0 < w → WeightedIntegral (envelope c d w) 1 4 I →
    I - flagPrice j*w ≤ 3/2*cap
  short : ∀ m w I, p = 3 → ν.Holds x 0 → ν.Holds (f.slope x) 0 →
    ν.Holds (x-1) m → 3 ≤ m → 0 < w →
    WeightedIntegral (envelope (m-3/2) (m-5/2) w) 1 4 I →
    I - S₀*w ≤ 3/2*(cap-1/2)
  nonunit : p = 3 → x ≠ 0 → 0 < ν.v x → Nonempty (FarChart R x cap)

theorem Tests.bound {R : Rules p ν J} {x : K} {z cap : ℝ}
    (t : Tests R f x cap) (e : Earn R f x z) : z ≤ cap := by
  cases e with
  | simple hp hx hs => exact t.unramified hp hx hs
  | neutral j hp hx hu hd => exact t.integral j hp hx hu hd
  | flag j hp hx hc hd hw =>
    obtain ⟨a,b,c,d⟩ := hw
    have h := t.signedUnit j _ _ _ _ hp hx hc hd (a.trans_le (b.trans c)) c a
      (gain_integral (flagPrice j) a b c d)
    linarith only [h]
  | near hp hx hs hc hm hw =>
    obtain ⟨a,b,c,d⟩ := hw
    have h := t.short _ _ _ hp hx hs hc hm a (gain_integral S₀ a b c d)
    linarith only [h]
  | @far d hp hx ht hd =>
    obtain ⟨dx,ix,dd⟩ := hd
    obtain ⟨F⟩ := t.nonunit hp hx.1 (hx.2.symm ▸ ht)
    have h3 : ν.v 3 = 1 := by rw [R.v3, if_pos hp]
    have h := R.A.chart_from_x h3 F.hz F.iz F.hu hx ht ix dd F.iu F.hs F.isInt
    rw [show (-1:ℝ)/2-2*d/3 = -(1/2+2*d/3) by ring] at h
    have h' := F.pair _ (by linarith) h
    unfold joint
    exact (div_le_iff₀ (by norm_num : (0:ℝ)<3/2)).mpr (by linarith only [h'])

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
