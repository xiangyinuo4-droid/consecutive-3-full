import Twelve.ThreeJets

/-!
At 3 with two units take t = 3/x. A polynomial formula for
x avoids division of first-order errors by nonunits.
-/
namespace Twelve
namespace LocalOrder
variable {K : Type*} [Field K] (ν : LocalOrder K)

theorem deepen {a : K} {s t : ℝ} (ha : ν.Deep a s) (h : t ≤ s) : ν.Deep a t :=
  ha.imp_right (le_trans h)

theorem deep_mul {a b : K} {s t : ℝ} (ha : ν.Deep a s) (hb : ν.Deep b t) :
    ν.Deep (a*b) (s+t) := by
  by_cases hz : a = 0
  · simp [Deep,hz]
  by_cases hz' : b = 0
  · simp [Deep,hz']
  exact Or.inr (by rw [ν.mul hz hz']; exact add_le_add (ha.resolve_left hz) (hb.resolve_left hz'))

theorem holds_mul {a b : K} {s t : ℝ} (ha : ν.Holds a s) (hb : ν.Holds b t) :
    ν.Holds (a*b) (s+t) :=
  ⟨mul_ne_zero ha.1 hb.1, by rw [ν.mul ha.1 hb.1,ha.2,hb.2]⟩

theorem lo {a : K} {s : ℝ} (ha : ν.Holds a s) : ν.Deep a s := Or.inr ha.2.ge

theorem holds_pow {a : K} {s : ℝ} (ha : ν.Holds a s) (n : ℕ) :
    ν.Holds (a^n) (n*s) :=
  ⟨pow_ne_zero _ ha.1, by rw [ν.power ha.1,ha.2]⟩

variable [CharZero K]

theorem reciprocal {W x : K} (hv : ν.v 3 = 1) (hw : ν.Deep W 1)
    (hx : x^4-W*x^3+18*x^2-27 = 0) :
    let t := 3/x
    ν.Holds t (1/4) ∧ t^4-6*t^2+W*t-3=0 ∧ x=t^3-6*t+W ∧
      ν.Holds (4*t^3-12*t+W) (3/4) ∧ ν.Deep (3*t^2-6) 1 := by
  have hX := ν.three_units hv hw hx
  let t := 3/x
  have ht : ν.Holds t (1/4) :=
    ⟨div_ne_zero (by norm_num) hX.1, by unfold t; rw [ν.quotient (by norm_num) hX.1,hv,hX.2]; norm_num⟩
  have h4 : ν.Holds 4 0 :=
    ⟨by norm_num,by rw [ν.order4,ν.order2_at_three hv]; norm_num⟩
  have h6 : ν.Holds 6 1 := by
    refine ⟨by norm_num,?_⟩
    rw [show (6:K)=2*3 by norm_num,ν.mul (by norm_num) (by norm_num),ν.order2_at_three hv,hv]
    norm_num
  have h3 : ν.Holds 3 1 := ⟨by norm_num,hv⟩
  have h12 : ν.Holds 12 1 := by
    simpa only [show (4:K)*3=12 by norm_num,zero_add] using ν.holds_mul h4 h3
  have hA : ν.Holds (4*t^3) (3/4) := by
    convert ν.holds_mul h4 (ν.holds_pow ht 3) using 1
    norm_num
  refine ⟨ht,?_,?_,?_,?_⟩
  · dsimp
    field_simp [hX.1]
    linear_combination -3*x^3*hx
  · dsimp
    field_simp [hX.1]
    linear_combination x*hx
  · rw [sub_eq_add_neg]
    exact ν.preserve (ν.preserve hA (Jet.deep_neg (ν.lo (ν.holds_mul h12 ht))) (by norm_num))
      hw (by norm_num)
  · rw [sub_eq_add_neg]
    exact ν.lower_add (ν.deepen (ν.lo (ν.holds_mul h3 (ν.holds_pow ht 2))) (by norm_num))
      (Jet.deep_neg (ν.lo h6))
end LocalOrder

namespace Jet
variable {K J : Type*} [Field K] [CommRing J] {ν : LocalOrder K} (A : Jet ν J)

theorem isub {x dx y dy : K} (a : A.bracket x dx ∈ A.I) (b : A.bracket y dy ∈ A.I) :
    A.bracket (x-y) (dx-dy) ∈ A.I := by
  have eq : A.bracket (x-y) (dx-dy) = A.bracket x dx - A.bracket y dy := by
    simp only [bracket,map_sub]; ring
  rw [eq]
  exact A.I.sub_mem a b

theorem iadd {x dx y dy : K} (a : A.bracket x dx ∈ A.I) (b : A.bracket y dy ∈ A.I) :
    A.bracket (x+y) (dx+dy) ∈ A.I := by
  rw [← A.add]
  exact A.I.add_mem a b

theorem imul {x dx y dy : K} (a : A.bracket x dx ∈ A.I) (b : A.bracket y dy ∈ A.I) :
    A.bracket (x*y) (dx*y+dy*x) ∈ A.I := by
  rw [← A.mul]
  exact A.I.mul_mem a b

theorem icube {x dx : K} (a : A.bracket x dx ∈ A.I) :
    A.bracket (x^3) (3*x^2*dx) ∈ A.I := by
  convert A.imul (A.imul a a) a using 2 <;> ring

theorem iconst (a : ℕ) : A.bracket (a:K) 0 ∈ A.I := by
  simpa [bracket] using natCast_mem A.I a

theorem izero {x dx : K} (a : A.bracket x dx ∈ A.I) (h : x = 0) :
    ν.Deep dx 0 := by
  rw [h, bracket,map_zero,zero_sub] at a
  exact A.detect (by simpa using A.I.neg_mem a)

variable [CharZero K]

theorem reciprocal_jet {W x dt : K} (hv : ν.v 3 = 1) (hw : ν.Deep W 1)
    (hx : x^4-W*x^3+18*x^2-27 = 0)
    (iw : A.lift W ∈ A.I) (it : A.bracket (3/x) dt ∈ A.I) :
    ν.Deep dt (-3/4) ∧ ∃ dx : K, A.bracket x dx ∈ A.I ∧ ν.Deep dx 0 := by
  let t := 3/x
  have iW : A.bracket W 0 ∈ A.I := by simpa [bracket] using iw
  have h3 : A.bracket (3:K) 0 ∈ A.I := by simpa using A.iconst 3
  have h6 : A.bracket (6:K) 0 ∈ A.I := by simpa using A.iconst 6
  obtain ⟨_,hf,hx',hd,he⟩ := ν.reciprocal hv hw hx
  have hf' : A.bracket (t^4-6*t^2+W*t-3) ((4*t^3-12*t+W)*dt) ∈ A.I := by
    convert A.isub (A.iadd (A.isub (A.imul (A.icube it) it)
      (A.imul h6 (A.imul it it))) (A.imul iW it)) h3 using 2 <;> unfold t <;> ring
  have hdt : ν.Deep dt (-3/4) := by
    convert ν.cancel_error hd (A.izero hf' hf) using 1
    ring
  refine ⟨hdt,(3*t^2-6)*dt,?_,ν.deepen (ν.deep_mul he hdt) (by norm_num)⟩
  have hz : A.bracket (t^3-6*t+W) ((3*t^2-6)*dt) ∈ A.I := by
    convert A.iadd (A.isub (A.icube it) (A.imul h6 it)) iW using 2
    unfold t
    ring
  change x=t^3-6*t+W at hx'
  rw [← hx'] at hz
  exact hz

/-- Any integral coefficient over x suffices. There is no assumption
that the lift of x equals the cube of the chosen lift of U. -/
theorem cube_loss {U dU x dx : K} {d : ℝ} (hv : ν.v 3 = 1)
    (hu : U^3 = x) (hx : ν.Holds x d) (iu : A.bracket U dU ∈ A.I)
    (ix : A.bracket x dx ∈ A.I) (hdx : ν.Deep dx 0) :
    ν.Holds U (d/3) ∧ ν.Deep dU (-(1 + 2*d/3)) := by
  have inz : U ≠ 0 := by intro h; apply hx.1; rw [← hu,h]; norm_num
  have hvu : ν.Holds U (d/3) := by
    have h := ν.power inz 3
    rw [hu,hx.2] at h
    norm_num at h
    exact ⟨inz,by linarith⟩
  have H := A.icube iu
  rw [hu] at H
  have he := ν.adjust_error hdx (A.difference ix H) le_rfl
  have h3 : ν.Holds 3 1 := ⟨by norm_num,hv⟩
  refine ⟨hvu,?_⟩
  convert ν.cancel_error (ν.holds_mul h3 (ν.holds_pow hvu 2)) he using 1
  push_cast
  ring

theorem nonunit_x {y z : K} (hv : ν.v 3 = 1) (hy : ν.Deep y 1)
    (hz : ν.Deep z (-2)) (iy : A.lb y z ∈ A.I) :
    ∃ dx : K, A.bracket (3*(y-1)) dx ∈ A.I ∧ ν.Deep dx 0 := by
  have h3 : ν.Holds 3 1 := ⟨by norm_num,hv⟩
  refine ⟨3*(y*z),?_,ν.deepen (ν.deep_mul (ν.lo h3) (ν.deep_mul hy hz)) (by norm_num)⟩
  have h := A.linear_integral iy 3 3
  norm_num at h
  rw [mul_sub,mul_one]
  exact h

end Jet
end Twelve
