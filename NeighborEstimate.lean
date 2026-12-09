import Std

-- H is the larger endpoint, r is rad(mt), s is the product of the primes
-- of the neighbouring number t that occur to the first power.
theorem neighbor_first_power_estimate {H r s K : Nat} (pos : 0 < H)
    (habc : H^11 ≤ K^11 * r^12) (hfac : r^6 ≤ H^5 * s^3) :
    H ≤ K^11 * s^6 := by
  have hrs : r^12 ≤ H^10 * s^6 := calc
    r^12 = (r^6)^2 := by rw [← Nat.pow_mul]
    _ ≤ (H^5 * s^3)^2 := Nat.pow_le_pow_left hfac 2
    _ = H^10 * s^6 := by rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
  have scaled : H * H^10 ≤ (K^11 * s^6) * H^10 := calc
    H * H^10 = H^11 := by rw [Nat.pow_succ H 10, Nat.mul_comm]
    _ ≤ K^11 * r^12 := habc
    _ ≤ K^11 * (H^10 * s^6) := Nat.mul_le_mul_left _ hrs
    _ = (K^11 * s^6) * H^10 := by rw [Nat.mul_comm (H^10) (s^6), Nat.mul_assoc]
  apply Nat.le_of_not_gt
  intro bad
  exact (Nat.not_lt_of_ge scaled) (Nat.mul_lt_mul_of_pos_right bad (Nat.pow_pos pos))
