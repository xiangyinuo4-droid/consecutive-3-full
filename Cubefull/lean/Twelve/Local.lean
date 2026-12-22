import Twelve.Pieces
import Twelve.Spectral
import Twelve.Orders

/-! Aggregation of the prescribed tests. The p-adic realization of these
test values on the twelve marks remains a separate mathematical obligation. -/
namespace Twelve
noncomputable section
open Finset

-- j = false for the numerator (short), true for the denominator (long).
def rate (j : Bool) : ℝ := if j then 0.0318 else 0.0682
def base (j : Bool) : ℝ := if j then gain S₁ 3 2 1.04 else gain S₀ 3 2 1.36
def inc (j : Bool) : ℝ := if j then gain S₁ 1 1 0.37 else gain S₀ 1 1 0.48
def even3 (j : Bool) : ℝ :=
  if j then gain S₁ (7/4) (1/2) 0.27 else gain S₀ (7/4) (1/2) 0.5

theorem prices (j : Bool) :
    0 ≤ rate j ∧ 12 * rate j ≤ base j ∧ 4 * rate j ≤ inc j ∧
    3 * rate j ≤ even3 j := by
  cases j <;> norm_num [base, rate, inc, even3] <;>
    constructor <;> first | constructor <;> linarith [gain_base_short, gain_base_long,
      gain_inc_short, gain_inc_long, gain_even_short, gain_even_long] |
      linarith [gain_base_short, gain_base_long, gain_inc_short, gain_inc_long,
        gain_even_short, gain_even_long]

def goodTest (j : Bool) (m : ℝ) : ℝ := base j + (m-3)*inc j

theorem good_lower (j : Bool) {m : ℝ} (hm : 3 ≤ m) :
    4*m*rate j ≤ goodTest j m := by
  obtain ⟨_, hb, hi, _⟩ := prices j
  unfold goodTest
  linarith [mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hm)]

def testTwo (j : Bool) (m : ℕ) : ℝ :=
  if m = 3 then even3 j else
  if m = 4 then 2 * inc j else
  (goodTest j (m-2 : ℝ) + 3 * (2/3) * base j) / 4

theorem two_lower (j : Bool) {m : ℕ} (hm : 3 ≤ m) :
    m * rate j ≤ testTwo j m := by
  obtain ⟨hr,hb,hi,he⟩ := prices j
  unfold testTwo
  split
  · subst m; norm_num; linarith
  split
  · subst m; norm_num; linarith
  have hg := good_lower j (show 3 ≤ (m:ℝ)-2 from by
    have h5 : (5:ℝ) ≤ m := by exact_mod_cast (show 5 ≤ m by omega)
    linarith)
  linarith

/-- Only the numerator can be divisible by 3 by our orientation.
At 3, include the finite height correction on the one quarter of unit roots. -/
def testThree (m : ℕ) : ℝ :=
  if m = 0 then joint 1 else
    (gain S₀ (3/2) (1/2) 0.5 + (m-3 : ℝ) * inc false + 1/2) / 4 +
    3/4 * joint (7/6)

theorem three_lower (m : ℕ) (hm : m = 0 ∨ 3 ≤ m) :
    m * rate false - 7/18 ≤ testThree m := by
  rcases hm with rfl|hm
  · norm_num [testThree,joint,min_def]
  rw [testThree, if_neg (by omega : m ≠ 0)]
  have h3 : (3:ℝ) ≤ m := by exact_mod_cast hm
  have hi := mul_le_mul_of_nonneg_left (prices false).2.2.1 (sub_nonneg.mpr h3)
  have hj : joint (7/6) = -17/36 := by norm_num [joint, min_def]
  rw [hj]
  simp only [rate, Bool.false_eq_true, if_false] at hi ⊢
  linarith only [gain_three_short, hi]

/-- At an ordinary prime with order 1 or 2, use zero weights.
The simple sector loses nothing, the triple sector loses at most
(1-m/3)/2 at each of its 3/4 of the points. This branch lets the
analytic interface quantify over neighbours not assumed cube-full. -/
def side (j : Bool) (p m : ℕ) : ℝ :=
  if m = 0 then 0 else if m < 3 then -((3:ℝ)-m)/8
  else if p = 2 then testTwo j m else goodTest j m / 4

theorem side_lower (j : Bool) (p m : ℕ) (hm : m = 0 ∨ 3 ≤ m) :
    m * rate j ≤ side j p m := by
  rcases hm with rfl|hm
  · simp [side]
  rw [side, if_neg (by omega : m ≠ 0),if_neg (not_lt.mpr hm)]
  split
  · exact two_lower j hm
  · linarith [good_lower j (show (3:ℝ) ≤ m by exact_mod_cast hm)]

def test (p a b : ℕ) : ℝ :=
  if p = 3 then testThree (a.factorization p)
  else side false p (a.factorization p) + side true p (b.factorization p)

theorem local_rates {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (fa : CubeFull a)
    (fb : CubeFull b) (orient : ¬ 3 ∣ b) {p : ℕ} (hp : p.Prime) :
    a.factorization p * rate false + b.factorization p * rate true -
      (if p = 3 then 7/18 else 0) ≤ test p a b := by
  have exp3 {n : ℕ} (hn : 0 < n) (fn : CubeFull n) :
      n.factorization p = 0 ∨ 3 ≤ n.factorization p := by
    by_cases hd : p ∣ n
    · exact Or.inr ((cubeFull_iff_orders hn).mp fn p hp hd)
    · exact Or.inl (Nat.factorization_eq_zero_of_not_dvd hd)
  unfold test
  by_cases he : p = 3
  · subst p
    simpa [Nat.factorization_eq_zero_of_not_dvd orient] using
      three_lower (a.factorization 3) (exp3 ha fa)
  · simp only [he, if_false, sub_zero]
    exact add_le_add (side_lower false _ _ (exp3 ha fa)) (side_lower true _ _ (exp3 hb fb))

def support (a b : ℕ) : Finset ℕ := insert 3 (a.primeFactors ∪ b.primeFactors)
def totalTest (a b : ℕ) : ℝ :=
  ∑ p ∈ support a b, test p a b * Real.log p

theorem sum_rates {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (fa : CubeFull a)
    (fb : CubeFull b) (orient : ¬ 3 ∣ b) :
    0.0682 * Real.log a + 0.0318 * Real.log b - 7/18 * Real.log 3 ≤ totalTest a b := by
  have hm : 3 ∈ support a b := by simp [support]
  have H := sum_le_sum (s := support a b) (f := fun p =>
    rate false * (a.factorization p * Real.log p) +
    rate true * (b.factorization p * Real.log p) -
    (if p = 3 then 7/18 * Real.log 3 else 0))
    (g := fun p => test p a b * Real.log p) (by
      intro p hp
      have hpr : Nat.Prime p := by
        simp only [support, mem_insert, mem_union] at hp
        rcases hp with rfl|hp|hp
        · decide
        · exact Nat.prime_of_mem_primeFactors hp
        · exact Nat.prime_of_mem_primeFactors hp
      have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hpr.one_le
      have raw := mul_le_mul_of_nonneg_right (local_rates ha hb fa fb orient hpr)
        (Real.log_nonneg hp1)
      by_cases he : p = 3
      · subst p; simp only [if_true] at raw ⊢; linarith only [raw]
      · simp only [he, if_false] at raw ⊢; linarith only [raw])
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
     log_vsum ha _ (by intro i hi; simp [support,hi]),
     log_vsum hb _ (by intro i hi; simp [support,hi]),
     sum_ite_eq', if_pos hm] at H
  exact H
end
end Twelve
