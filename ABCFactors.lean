import EventualThreeFull
import Mathlib.Data.Nat.Factorization.Basic

namespace ConsecutiveThreeFull

def rad (n : ℕ) := n.primeFactors.prod id

private theorem supports (f : Factors)
    (hf : ∀ pe ∈ f, IsPrime pe.1 ∧ 0 < pe.2) :
    0 < value f ∧ (value f).primeFactors = (f.map Prod.fst).toFinset := by
  induction f with
  | nil => simp [value]
  | cons pe l ih =>
    obtain ⟨p,e⟩ := pe
    obtain ⟨hp,he⟩ := hf (p,e) (by simp)
    have h : Nat.Prime p := Nat.prime_def.mpr hp
    have he' : 0 < e := he
    obtain ⟨hv,hs⟩ := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))
    refine ⟨Nat.mul_pos (pow_pos h.pos e) hv, ?_⟩
    rw [value, Nat.primeFactors_mul (pow_pos h.pos e).ne' hv.ne',
      Nat.primeFactors_pow _ he'.ne', h.primeFactors, hs]
    ext; simp

theorem rad_eq {n : ℕ} {f : Factors} (hf : FactorsOf n f) : rad n = radical f := by
  unfold rad
  rw [← hf.1, (supports f hf.2.2).2, List.prod_toFinset id hf.2.1]
  clear hf
  induction f with
  | nil => rfl
  | cons p l ih => simp only [List.map_cons, List.prod_cons, id_eq, radical, ih]

theorem factors_exist {n : ℕ} (hn : 0 < n) : ∃ f, FactorsOf n f := by
  let g := fun p => (p,n.factorization p)
  refine ⟨n.primeFactors.toList.map g, ?_, ?_, ?_⟩
  · have h (l : List ℕ) : value (l.map g) = (l.map fun p => p ^ n.factorization p).prod := by
      induction l with
      | nil => rfl
      | cons p l ih => simp only [List.map_cons, List.prod_cons, value, ih, g]
    rw [h, ← List.prod_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset]
    exact Nat.factorization_prod_pow_eq_self hn.ne'
  · simpa [List.map_map, g, Function.comp_def] using n.primeFactors.nodup_toList
  · intro pe h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    have hm := Finset.mem_toList.mp hp
    exact ⟨Nat.prime_def.mp (Nat.prime_of_mem_primeFactors hm),
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (show p ∈ n.factorization.support from hm))⟩

theorem rad_mul {a b : ℕ} (h : a.Coprime b) : rad (a*b) = rad a * rad b := by
  unfold rad
  rw [h.primeFactors_mul, Finset.prod_union h.disjoint_primeFactors]

def IntegerABC : Prop :=
  ∀ k : ℕ, 0 < k → ∃ K : ℕ, ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
    (a+b)^k ≤ K^k * rad (a*b*(a+b))^(k+1)

theorem abc_iff_integer : ABC ↔ IntegerABC := by
  have eq {a b : ℕ} (h : a.Coprime b) :
      rad (a*b*(a+b)) = rad a * rad b * rad (a+b) := by
    rw [rad_mul (Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_self_add_right.mpr h,
      (Nat.coprime_add_self_right.mpr h.symm)⟩), rad_mul h]
  constructor
  · intro h k hk
    obtain ⟨K,hK⟩ := h k hk
    refine ⟨K, fun a b ha hb hab => ?_⟩
    obtain ⟨f,hf⟩ := factors_exist ha
    obtain ⟨g,hg⟩ := factors_exist hb
    obtain ⟨l,hl⟩ := factors_exist (Nat.add_pos_left ha b)
    rw [eq hab, rad_eq hf, rad_eq hg, rad_eq hl]
    exact hK a b ha hb hab f g l hf hg hl
  · intro h k hk
    obtain ⟨K,hK⟩ := h k hk
    refine ⟨K, fun a b ha hb hab f g l hf hg hl => ?_⟩
    rw [← rad_eq hf, ← rad_eq hg, ← rad_eq hl, ← eq hab]
    exact hK a b ha hb hab

end ConsecutiveThreeFull
