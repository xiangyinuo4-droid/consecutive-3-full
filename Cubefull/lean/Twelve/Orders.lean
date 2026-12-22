import Twelve.Finite
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
Prime orders, the product formulation for neighbours, and the exact
weighted prime sum used to aggregate the local estimates.
-/
namespace Twelve

/-- Coprimality ensures no exponent is split across the two terms. -/
theorem cubeFull_mul_iff {a b : ℕ} (hc : a.Coprime b) :
    CubeFull (a*b) ↔ CubeFull a ∧ CubeFull b := by
  have no_common {p : ℕ} (hp : Nat.Prime p) (ha : p ∣ a) (hb : p ∣ b) : False := by
    have h := Nat.dvd_gcd ha hb
    rw [hc.gcd_eq_one] at h
    exact hp.ne_one (Nat.eq_one_of_dvd_one h)
  constructor
  · intro h
    constructor
    · intro p hp ha
      have co := hp.coprime_iff_not_dvd.mpr (no_common hp ha)
      exact (co.pow_left 3).dvd_of_dvd_mul_right (h p hp (dvd_mul_of_dvd_left ha b))
    · intro p hp hb
      have co := hp.coprime_iff_not_dvd.mpr (fun ha => no_common hp ha hb)
      exact (co.pow_left 3).dvd_of_dvd_mul_left (h p hp (dvd_mul_of_dvd_right hb a))
  · rintro ⟨h,k⟩ p hp hd
    rcases hp.dvd_mul.mp hd with ha | hb
    · exact dvd_mul_of_dvd_left (h p hp ha) b
    · exact dvd_mul_of_dvd_right (k p hp hb) a

theorem not_cubeFull_iff {m : ℕ} (hm : 0 < m) :
    ¬CubeFull m ↔ ∃ p : ℕ, Nat.Prime p ∧
      (m.factorization p = 1 ∨ m.factorization p = 2) := by
  rw [cubeFull_iff_orders hm]
  constructor
  · intro h
    by_contra nh
    apply h
    intro p hp hd
    have hv := hp.factorization_pos_of_dvd hm.ne' hd
    by_contra hg
    exact nh ⟨p,hp,by omega⟩
  · rintro ⟨p,hp,he⟩ h
    have hd := Nat.dvd_of_factorization_pos (n := m) (p := p) (by omega)
    have hg := h p hp hd
    omega

theorem product_iff (n : ℕ) (hn : 0 < n) :
    (¬(CubeFull n ∧ CubeFull (n+1))) ↔
      ∃ p : ℕ, Nat.Prime p ∧
        ((n*(n+1)).factorization p = 1 ∨ (n*(n+1)).factorization p = 2) := by
  have hc : n.Coprime (n+1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  rw [← cubeFull_mul_iff hc]
  exact not_cubeFull_iff (Nat.mul_pos hn (Nat.succ_pos n))

theorem log_vsum {n : ℕ} (hn : 0 < n) (s : Finset ℕ) (hs : n.primeFactors ⊆ s) :
    ∑ p ∈ s, (n.factorization p : ℝ) * Real.log p = Real.log n := by
  have sub : ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log p =
      ∑ p ∈ s, (n.factorization p : ℝ) * Real.log p := by
    apply Finset.sum_subset hs
    intro p _ hp
    have hzero : n.factorization p = 0 :=
      Finsupp.not_mem_support_iff.mp (show p ∉ n.factorization.support from hp)
    simp [hzero]
  have hprod := Nat.factorization_prod_pow_eq_self hn.ne'
  rw [Nat.prod_factorization_eq_prod_primeFactors] at hprod
  have hprod' := congrArg (fun x : ℕ => (x : ℝ)) hprod
  simp only [Nat.cast_prod, Nat.cast_pow] at hprod'
  rw [← sub, ← hprod', Real.log_prod]
  · simp only [Real.log_pow]
  · intro p hp
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)

end Twelve
