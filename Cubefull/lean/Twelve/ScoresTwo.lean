import Twelve.Specialize
import Twelve.EvenHigher

/-!
Explicit tests at 2 and a general scaled estimate used also at odd places.
All first-order rules are uniform in the local field. The resulting test
uses the sign of the even coordinate, not a prescribed choice of numerator.
-/
namespace Twelve.Paper
variable {K J : Type} [Field K] [CharZero K] [CommRing J] {ν : LocalOrder K}

theorem scaled_bound {p : ℕ} (R : Rules p ν J) {a b : ℕ} {x : K} {d k : ℝ}
    (ha : 0<a) (hs : ((a:K)-b)^2=1) (hf : Cover.Fibre (a:K) b x)
    (hy : ν.Deep ((x-1)/4) 0) (hz : ν.Holds ((x-1)/4+1) d) (hd : 0 ≤ d)
    (hx : ν.Holds x 0) (hw : ν.Holds (2*((x-1)/4)-1) 0)
    (hk : k ≤ if ν.v (((a:K)-b)*a/16) = 0 then 0 else -1) :
    ∃ l, R.valid (x-1) l ∧ ν.Deep l (min 0 (d+k)) := by
  let y := (x-1)/4
  let q := ((a:K)-b)*a/16
  have hq : q ≠ 0 := div_ne_zero (mul_ne_zero
    (show (a:K)-b ≠ 0 by intro h; simp [h] at hs) (Nat.cast_ne_zero.mpr ha.ne')) (by norm_num)
  have qr : RatElt q :=
    .div (.mul (.sub (.nat a) (.nat b)) (.nat a)) (by simpa using (RatElt.nat (K:=K) 16))
  have hX : ν.Holds (4*y+1) 0 := by rwa [show 4*y+1=x by unfold y;ring]
  have eq : y*(y+1)^3 = q*(4*y+1)^3 := Cover.signed_four hs hf
  have ny : y ≠ 0 := left_ne_zero_of_mul (show y*(y+1)^3 ≠ 0 by
    rw [eq]; exact mul_ne_zero hq (pow_ne_zero _ hX.1))
  obtain ⟨ly,vy⟩ := R.choose ny
  obtain ⟨lz,vz⟩ := R.choose hz.1
  obtain ⟨lx,vx⟩ := R.choose hX.1
  obtain ⟨lq,hq',eq'⟩ := R.compatible qr hq R.one vx vy vz (by rw [mul_one]; exact eq.symm)
  have ho : R.A.lb 1 0 = 1 := by simp [Jet.lb,Jet.bracket]
  rw [ho,mul_one] at eq'
  have hly := R.A.four_from_jet hy (ν.lo hz) hd hX hw hq (ν.deepen hq' hk)
    (R.integral vy hy) (R.integral vz (ν.deepen (ν.lo hz) hd)) (R.integral vx (ν.lo hX)) eq'
  have h := (R.four vy hly (min_le_left _ _)).1
  rwa [show 4*y=x-1 by unfold y;ring] at h

private theorem even_q {a b : K} {m : ℝ} (hv : ν.v 2 = 1)
    (ha : ν.Holds a m) (hs : (a-b)^2 = 1) :
    ν.Holds ((a-b)*a/16) (m-4) ∧ ν.Holds (16/((a-b)*a)) (4-m) := by
  have hn : a-b ≠ 0 := by intro h; simp [h] at hs
  have he := ν.power hn 2
  rw [hs,ν.unitOrder] at he
  norm_num at he
  have hu : ν.Holds (a-b) 0 := ⟨hn,by linarith⟩
  have h16 : ν.v 16 = 4 := by
    rw [show (16:K)=2^4 by norm_num,ν.power (by norm_num),hv]
    norm_num
  have hp : ν.Holds ((a-b)*a) m := by simpa using ν.holds_mul hu ha
  exact ⟨⟨div_ne_zero hp.1 (by norm_num),by rw [ν.quotient hp.1 (by norm_num),hp.2,h16]⟩,
    ⟨div_ne_zero (by norm_num) hp.1,by rw [ν.quotient (by norm_num) hp.1,hp.2,h16]⟩⟩

/-- At exact exponent three the reciprocal t=4/(X−1) has order 1/4.
Both the signed coefficient and the polynomial rule are checked. -/
private theorem even_three (R : Rules 2 ν J) (f : Form) (j : Bool)
    {a b : ℕ} {x : K} (ha : ν.Holds a 3) (hb : (b:K) ≠ 0)
    (hs : ((a:K)-b)^2=1) (hf : Cover.Fibre (a:K) b (signed j x)) :
    Earn R f x (gain (flagPrice j) (7/4) (1/2) (if j then 0.27 else 0.5)) := by
  have hv : ν.v 2 = 1 := by simpa using R.v2
  let X := signed j x
  let t := 4/(X-1)
  obtain ⟨ht,_,hX⟩ := ν.two_three hv ha hb hs hf
  have hi : ν.Holds X 0 := by
    have h := ν.preserve (show ν.Holds 1 0 from ⟨one_ne_zero,ν.unitOrder⟩)
      (ν.lo hX) (by norm_num)
    rwa [show 1+(signed j x-1)=X by unfold X;ring] at h
  refine .flag j (by decide) hi hX ?_ (by cases j <;> norm_num [Window])
  have hc : ν.Deep (16/(((a:K)-b)*a)) 0 :=
    ν.deepen (ν.lo (even_q hv ha hs).2) (by norm_num)
  have hr : RatElt (16/(((a:K)-b)*a)) :=
    .div (by simpa using (RatElt.nat (K:=K) 16)) (.mul (.sub (.nat a) (.nat b)) (.nat a))
  obtain ⟨l,vl⟩ := R.choose ht.1
  have hi' := R.integral vl (ν.deepen (ν.lo ht) (by norm_num))
  have hl := (R.A.two_from_jet hv ha hb hs hf (R.rat hr hc) hi').2
  rw [mul_div_cancel_left₀ _ ht.1] at hl
  have h := (R.four vl hl (by norm_num)).2
  have hn := sub_ne_zero.mpr (Cover.avoid ha.1 hb hs hf).2.1
  rw [show 4/(4/(signed j x-1)) = signed j x-1 by field_simp] at h
  rw [show (1:ℝ)/2-7/4= -5/4 by norm_num]
  exact h

private theorem scaled_two (R : Rules 2 ν J) (f : Form) (j : Bool)
    {a b : ℕ} {x : K} {c d w z : ℝ} (ha : 0<a) (hs : ((a:K)-b)^2=1)
    (hf : Cover.Fibre (a:K) b (signed j x))
    (hc : ν.Holds (signed j x-1) c) (hc2 : 2 ≤ c)
    (hz : ν.Holds (signed j x+3) z) (hz2 : 2 ≤ z)
    (hd : d-c ≤ z-2 + (if (a.factorization 2:ℝ)-4 = 0 then 0 else -1))
    (hwin : Window c d w) :
    Earn R f x (gain (flagPrice j) c d w) := by
  have hv : ν.v 2 = 1 := by simpa using R.v2
  let X := signed j x
  have hy : ν.Deep ((X-1)/4) 0 :=
    Or.inr (by rw [ν.quotient hc.1 (by norm_num),hc.2,ν.order4,hv];linarith)
  have hz' : ν.Holds ((X-1)/4+1) (z-2) := by
    rw [show (X-1)/4+1 = (X+3)/4 by ring]
    exact ⟨div_ne_zero hz.1 (by norm_num), by rw [ν.quotient hz.1 (by norm_num),
      hz.2,ν.order4,hv,mul_one]⟩
  obtain ⟨hx,hw⟩ := ν.four_units hv hy
  rw [show 4*((X-1)/4)+1=X by ring] at hx
  refine .flag j (by decide) hx hc ?_ hwin
  have hk := (even_q hv (R.vp a ha) hs).1.2
  obtain ⟨l,vl,hl⟩ := scaled_bound R ha hs hf hy hz' (by linarith) hx hw
    (k := if (a.factorization 2:ℝ)-4 = 0 then 0 else -1) (by rw [hk])
  exact ⟨l,vl,ν.deepen hl (le_min (sub_nonpos.mpr hwin.2.2.1) hd)⟩

/-- All four even-place tests, including the unique exceptional index
when the even valuation is strictly greater than four. -/
theorem scores_two (R : Rules 2 ν J) (f : Form) (j : Bool) {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hm : 3 ≤ a.factorization 2) (ob : ¬ 2 ∣ b)
    (hs : ((a:K)-b)^2=1) {x : Fin 4 → K}
    (hf : ∀ i, Cover.Fibre (a:K) b (signed j (x i)))
    (inj : Function.Injective (fun i => signed j (x i))) :
    ∃ k : Fin 4, ∀ i, Earn R f (x i) (evenSlot j (a.factorization 2) (decide (i=k))) := by
  have hv : ν.v 2 = 1 := by simpa using R.v2
  have va := R.vp a ha
  have vb : ν.Holds b 0 := by
    simpa only [Nat.factorization_eq_zero_of_not_dvd ob,Nat.cast_zero] using R.vp b hb
  by_cases hm3 : a.factorization 2 = 3
  · rw [hm3] at va ⊢
    norm_num at va
    refine ⟨0,fun i => ?_⟩
    exact even_three R f j va vb.1 hs (hf i)
  by_cases hm4 : a.factorization 2 = 4
  · rw [hm4] at va ⊢
    norm_num at va
    refine ⟨0,fun i => ?_⟩
    obtain ⟨hc,hz⟩ := (ν.two_depths hv va le_rfl vb hs (hf i)).2.resolve_right
      (fun h => lt_irrefl _ h.1)
    norm_num at hc
    simp only [evenSlot,show (4:ℕ) ≠ 3 by decide,if_false,if_true]
    exact scaled_two R f j ha hs (hf i) hc le_rfl hz le_rfl
      (by rw [hm4];norm_num) (by cases j <;> norm_num [Window,stepWeight])
  have hm5 : (5:ℝ) ≤ a.factorization 2 := by
    exact_mod_cast (by omega : 5 ≤ a.factorization 2)
  obtain ⟨k,hc,hz⟩ := ν.two_high_index hv va (by linarith) vb hs hf inj
  refine ⟨k,fun i => ?_⟩
  have hi := hc i
  have hi' := hz i
  simp only [evenSlot,hm3,hm4,if_false,decide_eq_true_eq]
  by_cases he : i = k
  · rw [if_pos he] at hi hi' ⊢
    apply scaled_two R f j ha hs (hf i) hi (by linarith) hi' le_rfl
    · split <;> linarith
    · cases j <;> norm_num [Window,goodWeight,baseWeight,stepWeight] <;>
        refine ⟨by linarith,by linarith,by linarith,by linarith⟩
  · rw [if_neg he] at hi hi' ⊢
    exact scaled_two R f j ha hs (hf i) hi le_rfl hi' (by linarith)
      (by split <;> linarith) (by cases j <;> norm_num [Window,baseWeight])

end Twelve.Paper
