import Twelve.Specialize

/-! Place 3 for the oriented cover. For two units the reciprocal quartic
gives an integral first coefficient. If 3 divides the numerator, the
simple sector is unique and the other three roots use a logarithmic test
on y=(x+3)/3. The quotient bracket is chosen last. -/
namespace Twelve.Paper
variable {K J : Type} [Field K] [CharZero K] [CommRing J]
  {ν : LocalOrder K} (R : Rules 3 ν J)

private theorem reciprocal_case {a b : ℕ} {x : K} (hv : ν.v 3 = 1)
    (oa : ¬ 3 ∣ a) (ob : ¬ 3 ∣ b) (pair : a+1=b ∨ b+1=a)
    (hs : ((a:K)-b)^2 = 1) (hf : Cover.Fibre (a:K) b x) :
    Earn R (form a b) x (joint 1) := by
  let W := ((a:K)-b)*(8*(a+b:K))
  have hx := ν.three_units_fibre hv oa ob pair hf
  have hd : 3 ∣ a+b := ⟨a/3+b/3+1,by omega⟩
  have hw : ν.Deep W 1 := by
    obtain ⟨k,hk⟩ := hd
    have hdif := ν.lower_add (ν.nat_integral a) (Jet.deep_neg (ν.nat_integral b))
    rw [← sub_eq_add_neg] at hdif
    have he : (8:K)*(a+b) = 3*((8*k:ℕ):K) := by
      rw [← Nat.cast_add,hk]
      push_cast
      ring
    unfold W
    rw [he]
    simpa using ν.deep_mul hdif
      (ν.deep_mul (show ν.Deep 3 1 from Or.inr hv.ge) (ν.nat_integral (8*k)))
  have hrat : RatElt W := by
    have eight : RatElt (8:K) := by simpa using (RatElt.nat (K:=K) 8)
    exact .mul (.sub (.nat a) (.nat b)) (.mul eight (.add (.nat a) (.nat b)))
  have hq : x^4-W*x^3+18*x^2-27=0 := (Cover.quartic_iff hs).mpr hf
  have ht : ν.Deep (3/x) 0 :=
    Or.inr (by rw [ν.quotient (by norm_num) hx.1,hv,hx.2]; norm_num)
  obtain ⟨l,vl⟩ := R.choose (div_ne_zero (by norm_num : (3:K) ≠ 0) hx.1)
  have it := R.integral vl ht
  unfold Jet.lb at it
  have dx := (R.A.reciprocal_jet hv hw hq (R.rat hrat (ν.deepen hw (by norm_num))) it).2
  have h := Earn.far (f:=form a b) (R:=R) rfl hx (by norm_num) dx
  norm_num at h
  exact h

private theorem nonunit_case {a b : ℕ} {x : K} {m : ℝ} (hv : ν.v 3 = 1)
    (ha : ν.Holds (a:K) m) (hm : 3 ≤ m) (hb : ν.Holds (b:K) 0)
    (hs : ((a:K)-b)^2 = 1) (hf : Cover.Fibre (a:K) b x) (hx : ν.Holds x 1) :
    Earn R (form a b) x (joint (7/6)) := by
  let y := (x+3)/3
  have hy : ν.Holds y (m/3) :=
    (ν.three_nonunit hv ha hm hb hs hf (by rw [hx.2]; norm_num)).2.2.1
  have hy1 : 1 ≤ ν.v y := by rw [hy.2]; linarith
  have h2 := ν.order2_at_three hv
  have h4 : ν.v 4 = 0 := by rw [ν.order4,h2,mul_zero]
  have h3y := mul_ne_zero (by norm_num : (3:K) ≠ 0) hy.1
  have h3y' := ν.mul (by norm_num : (3:K) ≠ 0) hy.1
  have h34 := ν.sub_large h3y (by norm_num : (4:K) ≠ 0) (by linarith)
  have h32 := ν.sub_large h3y (by norm_num : (2:K) ≠ 0) (by linarith)
  have hy2 := ν.sub_large hy.1 (by norm_num : (2:K) ≠ 0) (by linarith)
  rw [h4] at h34
  rw [h2] at h32 hy2
  obtain ⟨z,vz⟩ := R.choose hy.1
  obtain ⟨f,vf⟩ := R.choose h34.1
  obtain ⟨g,vg⟩ := R.choose h32.1
  obtain ⟨h,vh⟩ := R.choose hy2.1
  let q := (a:K)/b
  have nq : q ≠ 0 := div_ne_zero ha.1 hb.1
  have hr : RatElt q := .div (.nat a) (.nat b)
  have eq : q*(3*y-2)*(y-2)^3 = (3*y-4)*y^3 := by
    have hs' : (b:K)*(3*y-4)*y^3 = a*(3*y-2)*(y-2)^3 := Cover.at_three_nonunit hf
    unfold q
    field_simp [hb.1]
    linear_combination -hs'
  obtain ⟨u,hu,he⟩ := R.compatible hr nq vg vh vf vz eq
  have hu' : ν.Deep u (-1) := by
    split_ifs at hu
    · exact ν.deepen hu (by norm_num)
    · exact hu
  have iy := R.integral vz (Or.inr (by linarith))
  have hz := R.A.three_from_jet hv hy.1 hy1 nq hu' iy
    (R.integral vf (ν.lo h34)) (R.integral vg (ν.lo h32)) (R.integral vh (ν.lo hy2)) he
  have dx := R.A.nonunit_x hv (Or.inr hy1) hz iy
  rw [show 3*(y-1)=x by unfold y; ring] at dx
  have hh := Earn.far (f:=form a b) (R:=R) rfl hx (by norm_num) dx
  norm_num at hh
  exact hh

/-- One distinguished root and three other roots. In the all-unit case
the distinction is immaterial, so any of the four roots may be selected. -/
theorem scores_three {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (fa : CubeFull a) (ob : ¬ 3 ∣ b) (pair : a+1=b ∨ b+1=a)
    {x : Fin 4 → K} (hf : ∀ i, Cover.Fibre (a:K) b (x i))
    (sum : ∑ i, x i = ((a:K)-b)*(8*(a+b:K))) (inj : Function.Injective x) :
    ∃ j : Fin 4, ∀ i, Earn R (form a b) (x i)
      (threeSlot (a.factorization 3) (decide (i=j))) := by
  have hv : ν.v 3 = 1 := by simpa using R.v3
  have hs : ((a:K)-b)^2 = 1 := by
    rcases pair with h|h
    · rw [← h, Nat.cast_succ]; ring
    · rw [← h, Nat.cast_succ]; ring
  by_cases da : 3 ∣ a
  · have hm := (cubeFull_iff_orders ha).mp fa 3 (by decide) da
    have hm' : 3 ≤ (a.factorization 3:ℝ) := by exact_mod_cast hm
    have hn : a.factorization 3 ≠ 0 := by omega
    have va := R.vp a ha
    have vb : ν.Holds (b:K) 0 := by
      simpa only [Nat.factorization_eq_zero_of_not_dvd ob, Nat.cast_zero] using R.vp b hb
    obtain ⟨j,hj,uniq⟩ := ν.oriented_unique (ν.order2_at_three hv) va
      (by linarith) vb.1 hs hf sum inj
    refine ⟨j,fun i => ?_⟩
    rcases ν.three_split hv va hm' vb hs (hf i) with ⟨hx,hi⟩|⟨hx,hi⟩
    · have ij : i = j := uniq i hi
      simp only [threeSlot,hn,if_false,decide_eq_true_eq,ij,if_true]
      subst i
      refine Earn.near rfl hx ?_ hi hm' ?_
      · rw [form_slope]
        exact ν.three_simple hv hs (hf j) hx
      · unfold Window
        constructor
        · linarith
        · exact ⟨by linarith, by linarith, by linarith⟩
    · have ij : i ≠ j := by
        intro h
        subst i
        linarith [hi.2,hj.2]
      simp only [threeSlot,hn,if_false,decide_eq_true_eq,ij]
      exact nonunit_case R hv va hm' vb hs (hf i) hx
  · refine ⟨0,fun i => ?_⟩
    simp only [threeSlot,Nat.factorization_eq_zero_of_not_dvd da,if_true]
    exact reciprocal_case R hv da ob pair hs (hf i)

end Twelve.Paper
