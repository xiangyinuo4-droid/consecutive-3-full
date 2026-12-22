import Twelve.ScoresTwo

/-! The scaled logarithmic calculation works at every p ≥ 5. -/
namespace Twelve.Paper
variable {K J : Type} [Field K] [CharZero K] [CommRing J] {ν : LocalOrder K}

theorem good_window (j : Bool) {m : ℝ} (hm : 3 ≤ m) :
    Window m (m-1) (goodWeight j m) := by
  cases j <;> norm_num [Window, goodWeight, baseWeight, stepWeight] <;>
    repeat' first | apply And.intro | linarith

theorem scores_odd {p : ℕ} (R : Rules p ν J) (f : Form) (j : Bool)
    (p2 : p ≠ 2) (p3 : p ≠ 3)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hm : 3 ≤ a.factorization p)
    (hs : ((a:K)-b)^2=1) {x : Fin 4 → K}
    (hf : ∀ i, Cover.Fibre (a:K) b (signed j (x i)))
    (sum : ∑ i, signed j (x i) = ((a:K)-b)*(8*(a+b:K)))
    (inj : Function.Injective (fun i => signed j (x i))) :
    ∃ k : Fin 4, ∀ i, Earn R f (x i) (ordinarySlot j (a.factorization p) (decide (i=k))) := by
  let m : ℝ := a.factorization p
  have hm' : 3 ≤ m := by unfold m; exact_mod_cast hm
  have pos : 0 < m := by linarith
  have h2 : ν.v 2 = 0 := by rw [R.v2, if_neg p2]
  have h3 : ν.v 3 = 0 := by rw [R.v3, if_neg p3]
  have h4 : ν.v 4 = 0 := by rw [ν.order4, h2, mul_zero]
  have four {y : K} {d : ℝ} (h : ν.Holds y d) : ν.Holds (y/4) d :=
    ⟨div_ne_zero h.1 (by norm_num), by rw [ν.quotient h.1 (by norm_num),h.2,h4,sub_zero]⟩
  have hb' : (b:K) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have ha' : ν.Holds a m := R.vp _ ha
  obtain ⟨k,hk,hu⟩ := ν.oriented_unique h2 ha' pos hb' hs hf sum inj
  refine ⟨k,fun i => ?_⟩
  simp only [ordinarySlot,show a.factorization p ≠ 0 by omega,not_lt.mpr hm, if_false]
  obtain ⟨hx,h⟩ := ν.ordinary h2 h3 ha' pos hb' hs (hf i)
  have hw := ν.odd_four_unit h2 h3 ha' pos hb' hs (hf i)
  have hk' : (-1:ℝ) ≤ if ν.v (((a:K)-b)*a/16) = 0 then 0 else -1 := by
    split <;> norm_num
  have add : (signed j (x i)-1)/4+1 = (signed j (x i)+3)/4 := by ring
  rcases h with ⟨h1,hplus⟩|⟨h1,hplus⟩
  · have eq := scaled_bound R ha hs (hf i) (ν.deepen (ν.lo (four h1)) pos.le)
      (by rw [add];exact four hplus : ν.Holds _ 0) le_rfl hx hw hk'
    have he := hu i h1
    subst i
    simp only [decide_true, if_true]
    refine Earn.flag j p3 hx h1 ?_ (good_window j hm')
    rw [show m-1-m = -1 by ring]
    norm_num at eq
    exact eq
  · have ne : i ≠ k := by
      rintro rfl
      linarith [h1.2,hk.2]
    simp only [ne,decide_false,Bool.false_eq_true,if_false]
    apply Earn.neutral j p3 hx h1
    have eq := scaled_bound R ha hs (hf i) (ν.lo (four h1))
      (by rw [add];exact four hplus : ν.Holds _ (m/3)) (by linarith) hx hw hk'
    rwa [min_eq_left (by linarith : (0:ℝ) ≤ m/3 + -1)] at eq
end Twelve.Paper
