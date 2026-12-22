import Twelve.Reciprocal

/-!
For a positive-order U, put s(1-U) = ζ - ζ²U.
Use ζ² = -1-ζ, so that only one cyclotomic derivative occurs.
-/
namespace Twelve.Jet
variable {K J : Type*} [Field K] [CharZero K] [CommRing J]
  {ν : LocalOrder K} (A : Jet ν J)

theorem cyclo {ζ dz : K} (hv : ν.v 3 = 1) (hz : ζ^2+ζ+1=0)
    (iz : A.bracket ζ dz ∈ A.I) :
    ν.Holds (1+2*ζ) (1/2) ∧ ν.Deep dz (-1/2) := by
  have hq : (1+2*ζ)^2 = -3 := by linear_combination 4*hz
  have hn : 1+2*ζ ≠ 0 := by intro h; rw [h] at hq; norm_num at hq
  have h := ν.power hn 2
  rw [hq,ν.neg,hv] at h
  norm_num at h
  have hd : ν.Holds (1+2*ζ) (1/2) := ⟨hn,by linarith⟩
  have ie : A.bracket (ζ^2+ζ+1) ((1+2*ζ)*dz) ∈ A.I := by
    convert A.iadd (A.iadd (A.imul iz iz) iz) (A.iconst 1) using 2 <;> push_cast <;> ring
  refine ⟨hd,?_⟩
  convert ν.cancel_error hd (A.izero ie hz) using 1
  norm_num

theorem chart {ζ dz U dU s ds : K} {l : ℝ}
    (hv : ν.v 3 = 1) (hz : ζ^2+ζ+1=0) (iz : A.bracket ζ dz ∈ A.I)
    (hu : U ≠ 0) (hu' : 0 < ν.v U) (iu : A.bracket U dU ∈ A.I)
    (hs : s*(1-U) = ζ-ζ^2*U) (is' : A.bracket s ds ∈ A.I)
    (hd : ν.Deep dU l) :
    ν.Deep ds (min (-1/2) (l+1/2)) := by
  have h1 : ν.Holds (1-U) 0 := by
    rw [sub_eq_add_neg]
    simpa only [ν.unitOrder] using ν.add_small one_ne_zero (neg_ne_zero.mpr hu)
      (by rw [ν.unitOrder,ν.neg]; exact hu')
  have h2 : ν.Holds (1+U) 0 := by
    simpa only [ν.unitOrder] using ν.add_small one_ne_zero hu (by rwa [ν.unitOrder])
  obtain ⟨hc,hz'⟩ := A.cyclo hv hz iz
  have he : (s+1+ζ)*(1-U) = 1+2*ζ := by linear_combination hs - U*hz
  have hn := left_ne_zero_of_mul (show (s+1+ζ)*(1-U) ≠ 0 by rw [he]; exact hc.1)
  have h3 : ν.Holds (s+1+ζ) (1/2) := by
    have eq := ν.mul hn h1.1
    rw [he,hc.2,h1.2,add_zero] at eq
    exact ⟨hn,eq.symm⟩
  have eq : s*(1-U) - (ζ+(1+ζ)*U) = 0 := by linear_combination hs - U*hz
  have ii : A.bracket (1:K) 0 ∈ A.I := by simpa using A.iconst 1
  have hi : A.bracket (s*(1-U) - (ζ+(1+ζ)*U))
      (ds*(1-U) - (dz*(1+U)+dU*(s+1+ζ))) ∈ A.I := by
    convert A.isub (A.imul is' (A.isub ii iu)) (A.iadd iz (A.imul (A.iadd ii iz) iu)) using 2
    ring
  have herr := deep_neg (A.izero hi eq)
  rw [neg_sub] at herr
  have hlo : ν.Deep (dz*(1+U)+dU*(s+1+ζ)) (min (-1/2) (l+1/2)) :=
    ν.lower_add (ν.deepen (ν.deep_mul hz' (ν.lo h2)) (by rw [add_zero]; exact min_le_left _ _))
      (ν.deepen (ν.deep_mul hd (ν.lo h3)) (min_le_right _ _))
  have hv' := ν.adjust_error hlo herr ((min_le_left _ _).trans (by norm_num))
  rw [mul_comm] at hv'
  simpa using ν.cancel_error h1 hv'

theorem chart_from_x {ζ dz U dU s ds x dx : K} {d : ℝ}
    (hv : ν.v 3 = 1) (hz : ζ^2+ζ+1=0) (iz : A.bracket ζ dz ∈ A.I)
    (hu : U^3 = x) (hx : ν.Holds x d) (hp : 0 < d)
    (ix : A.bracket x dx ∈ A.I) (hdx : ν.Deep dx 0)
    (iu : A.bracket U dU ∈ A.I)
    (hs : s*(1-U) = ζ-ζ^2*U) (is' : A.bracket s ds ∈ A.I) :
    ν.Deep ds (-1/2-2*d/3) := by
  obtain ⟨hU,hdU⟩ := A.cube_loss hv hu hx iu ix hdx
  apply ν.deepen (A.chart hv hz iz hU.1 (by rw [hU.2]; positivity) iu hs is' hdU)
  exact le_min (by linarith) (by linarith)


theorem chart_unit_inputs {ζ dz U dU s ds W dt : K}
    (hv : ν.v 3 = 1) (hz : ζ^2+ζ+1=0) (iz : A.bracket ζ dz ∈ A.I)
    (hw : ν.Deep W 1) (hx : (U^3)^4-W*(U^3)^3+18*(U^3)^2-27=0)
    (iw : A.lift W ∈ A.I) (it : A.bracket (3/U^3) dt ∈ A.I)
    (iu : A.bracket U dU ∈ A.I)
    (hs : s*(1-U) = ζ-ζ^2*U) (is' : A.bracket s ds ∈ A.I) :
    ν.Deep ds (-1) := by
  obtain ⟨_,dx,ix,hdx⟩ := A.reciprocal_jet hv hw hx iw it
  have h := A.chart_from_x hv hz iz rfl (ν.three_units hv hw hx) (by norm_num) ix hdx iu hs is'
  norm_num at h
  exact h

theorem chart_nonunit_input {ζ dz U dU s ds y z q u f g h : K}
    (hv : ν.v 3 = 1) (hz : ζ^2+ζ+1=0) (iz : A.bracket ζ dz ∈ A.I)
    (hy : y ≠ 0) (hy1 : 1 ≤ ν.v y) (hx : U^3 = 3*(y-1))
    (hq : q ≠ 0) (hu : ν.Deep u (-1))
    (iy : A.lb y z ∈ A.I) (i4 : A.lb (3*y-4) f ∈ A.I)
    (i2 : A.lb (3*y-2) g ∈ A.I) (i1 : A.lb (y-2) h ∈ A.I)
    (he : A.lb q u * A.lb (3*y-2) g * A.lb (y-2) h ^ 3 =
      A.lb (3*y-4) f * A.lb y z ^ 3)
    (iu : A.bracket U dU ∈ A.I)
    (hs : s*(1-U) = ζ-ζ^2*U) (is' : A.bracket s ds ∈ A.I) :
    ν.Deep ds (-7/6) := by
  have hz' := A.three_from_jet hv hy hy1 hq hu iy i4 i2 i1 he
  obtain ⟨dx,ix,hdx⟩ := A.nonunit_x hv (Or.inr hy1) hz' iy
  have hy' := ν.sub_large hy one_ne_zero (by rw [ν.unitOrder]; linarith)
  rw [ν.unitOrder] at hy'
  have hx' : ν.Holds (3*(y-1)) 1 := by
    simpa only [add_zero] using ν.holds_mul (show ν.Holds 3 1 from ⟨by norm_num,hv⟩) hy'
  have ht := A.chart_from_x hv hz iz hx hx' (by norm_num) ix hdx iu hs is'
  norm_num at ht
  simpa only [neg_div] using ht

end Twelve.Jet
