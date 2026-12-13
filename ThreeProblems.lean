import ABCFactors

namespace ConsecutiveThreeFull

/-- For positive m, rad(m)^k divides m iff every prime exponent is at least k. -/
def Full (k m : ℕ) : Prop := 0 < m ∧ rad m ^ k ∣ m

theorem full_iff {m k : ℕ} (hm : 0 < m) :
    Full k m ↔ ∀ p : ℕ, p.Prime → p ∣ m → p^k ∣ m := by
  constructor
  · intro h p hp hd
    have hmem := Nat.mem_primeFactors.mpr ⟨hp, hd, hm.ne'⟩
    exact dvd_trans (pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem id hmem) k) h.2
  · intro h
    refine ⟨hm, ?_⟩
    unfold rad
    rw [← Finset.prod_pow]
    have he : (∏ p ∈ m.primeFactors, p ^ m.factorization p) = m :=
      Nat.factorization_prod_pow_eq_self hm.ne'
    refine dvd_trans (Finset.prod_dvd_prod_of_dvd _ _ ?_) (dvd_of_eq he)
    intro p hp
    obtain ⟨hprime,hdiv,hne⟩ := Nat.mem_primeFactors.mp hp
    exact pow_dvd_pow p ((hprime.pow_dvd_iff_le_factorization hne).mp (h p hprime hdiv))

theorem mixed_bound {a c : ℕ} (ha : Full 2 a) (hc : Full 3 c) (h : a+1=c) :
    rad (a*c)^6 < c^5 := by
  have hp : a.Coprime c := h ▸ Nat.coprime_self_add_right.mpr (Nat.coprime_one_right a)
  rw [rad_mul hp, Nat.mul_pow]
  calc
    _ = (rad a ^ 2)^3 * (rad c ^ 3)^2 := by rw [← pow_mul, ← pow_mul]
    _ ≤ a^3 * c^2 := Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_of_dvd ha.1 ha.2) _)
      (Nat.pow_le_pow_left (Nat.le_of_dvd hc.1 hc.2) _)
    _ < c^3 * c^2 := Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_left (by omega) (by decide)) (pow_pos hc.1 _)
    _ = c^5 := (pow_add c 3 2).symm

theorem mixed_eventually (h : ABC) :
    ∃ N : ℕ, 0 < N ∧ ∀ a ≥ N, ¬ (Full 2 a ∧ Full 3 (a+1)) := by
  obtain ⟨K,hK⟩ := abc_iff_integer.mp h 11 (by decide)
  refine ⟨K^11+1, Nat.succ_pos _, ?_⟩
  intro a ha pair
  let c := a+1
  have hc : 0 < c := Nat.succ_pos _
  have b := hK a 1 pair.1.1 (by decide) (Nat.coprime_one_right a)
  rw [Nat.mul_one] at b
  have r := mixed_bound pair.1 pair.2 rfl
  have hle : c * c^10 ≤ K^11 * c^10 := calc
    c * c^10 = c^11 := by rw [pow_succ c 10, Nat.mul_comm]
    _ ≤ K^11 * rad (a*c)^12 := b
    _ ≤ K^11 * (c^5)^2 := by
      rw [show 12 = 6 * 2 by decide, pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left r.le _)
    _ = K^11 * c^10 := by rw [← pow_mul]
  exact Nat.not_lt_of_ge hle (Nat.mul_lt_mul_of_pos_right
    (show K^11 < c from Nat.lt_trans ha (Nat.lt_succ_self a)) (pow_pos hc _))

theorem double_eventually (h : ABC) :
    ∃ N : ℕ, 0 < N ∧ ∀ a ≥ N, ¬ (Full 3 a ∧ Full 3 (a+1)) := by
  obtain ⟨N,hN,b⟩ := mixed_eventually h
  exact ⟨N,hN,fun a ha p => b a ha ⟨⟨p.1.1, dvd_trans
    (pow_dvd_pow (rad a) (by decide : 2 ≤ 3)) p.1.2⟩,p.2⟩⟩

theorem triple_reduction {n : ℕ} (a : Full 2 n) (b : Full 2 (n+1)) (d : Full 2 (n+2)) :
    Full 2 (n*(n+2)) ∧ Full 3 (n*(n+2)+1) := by
  have eq : n*(n+2)+1 = (n+1)^2 := by
    rw [Nat.pow_two, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_add,
      Nat.mul_one, Nat.mul_succ n 1, Nat.mul_one]
    omega
  rw [eq]
  have hr : rad (n*(n+2)) ∣ rad n * rad (n+2) := by
    unfold rad
    rw [Nat.primeFactors_mul a.1.ne' d.1.ne']
    exact ⟨_, (Finset.prod_union_inter (s₁ := n.primeFactors)
      (s₂ := (n+2).primeFactors) (f := id)).symm⟩
  refine ⟨⟨Nat.mul_pos a.1 d.1, dvd_trans (pow_dvd_pow_of_dvd hr 2) ?_⟩,
    pow_pos b.1 _, ?_⟩
  · rw [mul_pow]
    exact mul_dvd_mul a.2 d.2
  · unfold rad
    rw [Nat.primeFactors_pow _ (by decide : 2 ≠ 0)]
    have h4 := pow_dvd_pow_of_dvd b.2 2
    rw [← pow_mul] at h4
    exact dvd_trans (pow_dvd_pow _ (by decide : 3 ≤ 2*2)) h4

theorem triple_eventually (h : ABC) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, ¬ (Full 2 n ∧ Full 2 (n+1) ∧ Full 2 (n+2)) := by
  obtain ⟨N,hN,b⟩ := mixed_eventually h
  exact ⟨N,hN,fun n hn p => b _ (hn.trans (Nat.le_mul_of_pos_right n (Nat.succ_pos _)))
    (triple_reduction p.1 p.2.1 p.2.2)⟩

end ConsecutiveThreeFull
