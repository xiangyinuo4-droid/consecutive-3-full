import Std

/-!
Arithmetic reduction for consecutive 3-full integers (Lean 4.19, Std).
Let c = n + 1 and R = rad(nc).  With H(j) = 2^((2^((2^j)^50))^3),
take T = 3^H(192000) and U = 3^H(191999).
OpenAI's log_radical_bound at 1/3 and 64000/191999, respectively,
gives the two implications named atT and atU below (using log 3 > 1).
This file checks the integer deductions, with both bounds as hypotheses.
It does not import the upstream abc formalization.
-/

namespace EffectiveThreeFull

set_option exponentiation.threshold 400000

def digits (j : Nat) : Nat := 2^((2^j)^50)
def height (j : Nat) : Nat := 2^((digits j)^3)

private theorem double_power (x y k : Nat) (hk : 0 < k) (h : x * 2 ≤ y) :
    x^k * 2 ≤ y^k := by
  have htwo : 2 ≤ 2^k := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hk
  calc
    x^k * 2 ≤ x^k * 2^k := Nat.mul_le_mul_left _ htwo
    _ = (x * 2)^k := (Nat.mul_pow _ _ _).symm
    _ ≤ y^k := Nat.pow_le_pow_left h _

theorem height_step (j : Nat) : height j ^ 2 ≤ height (j+1) := by
  have h1 := double_power (2^j) (2^(j+1)) 50 (by decide) (by simp only [Nat.pow_succ, Nat.le_refl])
  have h2 : digits j ^ 2 ≤ digits (j+1) := by
    unfold digits
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) h1
  have h3 : 2 ≤ digits j := by
    unfold digits
    have hpos : 1 ≤ (2^j)^50 := Nat.pow_pos (Nat.pow_pos (by decide))
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hpos
  have h4 : digits j * 2 ≤ digits (j+1) := by
    apply Nat.le_trans _ h2
    rw [Nat.pow_two]
    exact Nat.mul_le_mul_left _ h3
  unfold height
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (double_power _ _ 3 (by decide) h4)

theorem height_large {j : Nat} (hj : 1 ≤ j) : 383998 ≤ height j := by
  have h : (2:Nat) ≤ 2^j := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hj
  have hs : 2 ≤ (2^j)^50 := Nat.le_trans (by decide : 2 ≤ 2^50) (Nat.pow_le_pow_left h _)
  have hd : 4 ≤ digits j := Nat.pow_le_pow_right (by decide : 0 < 2) hs
  have h19 : 19 ≤ digits j ^ 3 := Nat.le_trans (by decide : 19 ≤ 4^3) (Nat.pow_le_pow_left hd _)
  exact Nat.le_trans (by decide : 383998 ≤ 2^19) (Nat.pow_le_pow_right (by decide) h19)

/-- The numerical gap between consecutive threshold exponents. -/
theorem gap_from_exponents {h k : Nat} (hl : 383998 ≤ h) (hk : h^2 ≤ k) :
    (3^h)^(2*191999) ≤ 3^k := by
  rw [← Nat.pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.le_trans _ hk
  rw [Nat.pow_two]
  exact Nat.mul_le_mul_left h hl

/-- For a candidate the factor d can be taken to be either
n(n+1)/R³ or the cube-free coefficient product AB. -/
theorem bound {c R d T U : Nat}
    (hr : 0 < R) (hd : 0 < d) (hprod : d * R^3 < c^2)
    (atT : T ≤ c → c^2 < R^3)
    (atU : U ≤ c → c^127999 < R^191999)
    (gap : U^(2*191999) ≤ T) :
    c < T ∧ d^191999 < T := by
  have hR : R^3 < c^2 :=
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hd) hprod
  have hcT : c < T := Nat.lt_of_not_ge fun h => Nat.not_lt_of_ge (Nat.le_of_lt hR) (atT h)
  refine ⟨hcT, ?_⟩
  by_cases h : U ≤ c
  · have aux : d^191999 * c^(127999*3) < c * c^(127999*3) := calc
      d^191999 * c^(127999*3) = d^191999 * (c^127999)^3 := by rw [Nat.pow_mul]
      _ ≤ d^191999 * (R^191999)^3 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_lt (atU h)) 3)
      _ = (d * R^3)^191999 := by
        rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm 191999 3]
      _ < (c^2)^191999 := Nat.pow_lt_pow_left hprod (by decide)
      _ = c * c^(127999*3) := by
        rw [← Nat.pow_mul, show 2*191999 = 127999*3 + 1 by decide,
          Nat.pow_succ, Nat.mul_comm]
    exact Nat.lt_trans (Nat.lt_of_mul_lt_mul_right aux) hcT
  · have hd' : d < c^2 :=
      Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.pow_pos hr)) hprod
    have hdU := Nat.lt_of_lt_of_le hd' (Nat.pow_le_pow_left (Nat.le_of_not_ge h) 2)
    have hs := Nat.pow_lt_pow_left hdU (by decide : 191999 ≠ 0)
    rw [← Nat.pow_mul] at hs
    exact Nat.lt_of_lt_of_le hs gap

/-- Apply the bounds at the exact two thresholds, keeping towers symbolic. -/
theorem explicit_reduction {c R d : Nat} (hr : 0 < R) (hd : 0 < d)
    (hprod : d * R^3 < c^2)
    (atT : 3^(height 192000) ≤ c → c^2 < R^3)
    (atU : 3^(height 191999) ≤ c → c^127999 < R^191999) :
    c < 3^(height 192000) ∧ d^191999 < 3^(height 192000) := by
  apply bound hr hd hprod atT atU
  exact gap_from_exponents (height_large (by decide : 1 ≤ 191999)) (height_step 191999)

/-- An estimate with multiplier 100 is incompatible with any candidate
whose excess factor is at least 10000. -/
theorem small_multiplier {c R d : Nat}
    (hprod : d * R^3 < c^2) (hd : 10000 ≤ d) (hestimate : c^2 ≤ 10000 * R^3) :
    False := by
  exact Nat.not_lt_of_ge (Nat.le_trans hestimate (Nat.mul_le_mul_right _ hd)) hprod

end EffectiveThreeFull
