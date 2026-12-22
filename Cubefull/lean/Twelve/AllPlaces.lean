import Twelve.ScoresOdd
import Twelve.ScoresThree

/-! Pointwise local estimates on the full fibre. Each place is free
to have a different distinguished root. No permutation or matching
assumption between different local fields is made. -/
namespace Twelve.Paper
open Finset
variable {K J : Type} [Field K] [CharZero K] [CommRing J] {ν : LocalOrder K}

private theorem add_four (g : Bool → ℝ) (k : Fin 4) :
    (∑ i : Fin 4, g (decide (i=k))) = g true + 3 * g false := by
  fin_cases k <;> simp +decide [Fin.sum_univ_succ] <;> ring

theorem side_earned {p : ℕ} (R : Rules p ν J) (f : Form) (j : Bool) (p3 : p ≠ 3)
    {a b : ℕ} (ha : 0<a) (hb : 0<b) (hm : 3 ≤ a.factorization p)
    (ob : ¬ p ∣ b) (hs : ((a:K)-b)^2=1) {x : Fin 4 → K}
    (hf : ∀ i, Cover.Fibre (a:K) b (signed j (x i)))
    (sum : ∑ i, signed j (x i) = ((a:K)-b)*(8*(a+b:K)))
    (inj : Function.Injective (fun i => signed j (x i))) :
    ∃ e : Fin 4 → ℝ, (∀ i, Earn R f (x i) (e i)) ∧
      4 * side j p (a.factorization p) ≤ ∑ i, e i := by
  have ex : ∃ k : Fin 4, ∀ i, Earn R f (x i)
      (sideSlot j p (a.factorization p) (decide (i=k))) := by
    by_cases h2 : p = 2
    · subst p
      simpa only [sideSlot,hm, and_self,if_true] using scores_two R f j ha hb hm ob hs hf inj
    · simpa only [sideSlot,h2,false_and,if_false] using
        scores_odd R f j h2 p3 ha hb hm hs hf sum inj
  obtain ⟨k,he⟩ := ex
  exact ⟨_,he, (side_four j p (a.factorization p)).trans_eq (add_four _ k).symm⟩

theorem pass_all {a b : ℕ} (ha : 0<a) (hb : 0<b)
    (fa : CubeFull a) (fb : CubeFull b) (ob : ¬ 3 ∣ b) (pair : a+1=b ∨ b+1=a)
    (p : ℕ) (hp : Nat.Prime p) : Pass (form a b) p (test p a b) := by
  intro K J _ _ _ v R x hinj he hsum
  have hs : ((a:K)-b)^2=1 := by
    rcases pair with h|h <;> rw [← h,Nat.cast_add,Nat.cast_one] <;> ring
  have hf (i) : Cover.Fibre (a:K) b (x i) :=
    (Cover.quartic_iff hs).mp ((form_eval a b (x i)).symm.trans (he i))
  have hsum' : ∑ i, x i = ((a:K)-b)*(8*(a+b:K)) := by
    rw [hsum]
    unfold form
    push_cast
    ring
  unfold test
  by_cases h3 : p = 3
  · subst p
    rw [if_pos rfl]
    obtain ⟨k,ek⟩ := scores_three R ha hb fa ob pair hf hsum' hinj
    have ht : a.factorization 3 = 0 ∨ 3 ≤ a.factorization 3 := by
      by_cases h : 3 ∣ a
      · exact Or.inr ((cubeFull_iff_orders ha).mp fa 3 hp h)
      exact Or.inl (Nat.factorization_eq_zero_of_not_dvd h)
    exact ⟨_,ek,(three_four _ ht).trans_eq (add_four _ k).symm⟩
  rw [if_neg h3]
  have cop : a.Coprime b := by
    rcases pair with h|h
    · rw [← h]; exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    · rw [← h]; exact (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)).symm
  have sep (h : p ∣ a) (h' : p ∣ b) : False :=
    hp.ne_one (Nat.eq_one_of_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd h h'))
  have zero (j : Bool) {m : ℕ} (h : ¬p ∣ m) : side j p (m.factorization p) = 0 := by
    simp [side,Nat.factorization_eq_zero_of_not_dvd h]
  by_cases da : p ∣ a
  · rw [zero true (sep da),add_zero]
    exact side_earned R (form a b) false h3 ha hb
      ((cubeFull_iff_orders ha).mp fa p hp da) (sep da) hs (x:=x) hf hsum' hinj
  rw [zero false da,zero_add]
  by_cases db : p ∣ b
  · have sf : ((b:K)-a)^2=1 := by rw [← neg_sub,neg_sq,hs]
    apply side_earned R (form a b) true h3 hb ha
      ((cubeFull_iff_orders hb).mp fb p hp db) da sf (x:=x) (fun i => Cover.flip (hf i))
    · simp only [signed,if_true,sum_neg_distrib,hsum']
      ring
    · intro i k hik
      exact hinj (neg_injective hik)
  rw [zero true db,mul_zero]
  have h2 : p ≠ 2 := by rintro rfl; omega
  have v2 := R.v2
  have v3 := R.v3
  rw [if_neg h2] at v2
  rw [if_neg h3] at v3
  have va := R.vp a ha
  have vb := R.vp b hb
  rw [Nat.factorization_eq_zero_of_not_dvd da,Nat.cast_zero] at va
  rw [Nat.factorization_eq_zero_of_not_dvd db,Nat.cast_zero] at vb
  refine ⟨fun _ => 0,fun i => ?_,by simp⟩
  obtain ⟨hx,hd⟩ := v.ordinary_unit v2 v3 va vb hs (hf i)
  exact .simple h3 hx (by rwa [form_slope])

theorem all_tests {a b : ℕ} (ha : 0<a) (hb : 0<b) (fa : CubeFull a)
    (fb : CubeFull b) (ob : ¬3 ∣ b) (pair : a+1=b ∨ b+1=a) (p : ℕ) (hp : Nat.Prime p) :
    Pass (form a b) p (if p ∈ support a b then test p a b else 0) := by
  have t := pass_all ha hb fa fb ob pair p hp
  split
  · exact t
  next h =>
    have d : p ≠ 3 ∧ ¬p ∣ a ∧ ¬p ∣ b := by
      simpa [support,Nat.mem_primeFactors,hp,ha.ne',hb.ne'] using h
    simpa [test,d.1,side,Nat.factorization_eq_zero_of_not_dvd d.2.1,
      Nat.factorization_eq_zero_of_not_dvd d.2.2] using t
end Twelve.Paper
