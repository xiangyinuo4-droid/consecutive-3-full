import Twelve.Weights

/-! A place can single out any three of the twelve points.
Use a separate permutation at every place, before summing the local tests.
All first or second orders at ordinary primes are assigned zero weights. -/
noncomputable section
namespace Twelve
open Finset Real
abbrev Marks := Fin 4 × Fin 3

def ordinarySlot (j : Bool) (m : ℕ) (special : Bool) : ℝ :=
  if m = 0 then 0
  else if m < 3 then (if special then 0 else ((m:ℝ)/3-1)/2)
  else if special then gain (flagPrice j) m (m-1) (goodWeight j m) else 0

def evenSlot (j : Bool) (m : ℕ) (special : Bool) : ℝ :=
  if m = 3 then gain (flagPrice j) (7/4) (1/2) (if j then 0.27 else 0.5)
  else if m = 4 then gain (flagPrice j) 2 2 (2*stepWeight j)
  else if special then gain (flagPrice j) (m-2) (m-3) (goodWeight j (m-2))
  else gain (flagPrice j) 2 (4/3) ((2/3)*baseWeight j)

def sideSlot (j : Bool) (p m : ℕ) (special : Bool) : ℝ :=
  if p = 2 ∧ 3 ≤ m then evenSlot j m special else ordinarySlot j m special

def threeSlot (m : ℕ) (special : Bool) : ℝ :=
  if m = 0 then joint 1 else
  if special then gain S₀ (m-3/2) (m-5/2) (0.5+(m-3)*0.48) + 1/2
  else joint (7/6)

theorem side_four (j : Bool) (p m : ℕ) :
    4*side j p m ≤ sideSlot j p m true + 3*sideSlot j p m false := by
  by_cases hz : m = 0
  · simp [side, sideSlot, ordinarySlot, hz]
  by_cases hl : m < 3
  · simp only [side,sideSlot,ordinarySlot,not_le.mpr hl, and_false,hz,hl,if_false,if_true,
      Bool.false_eq_true]
    linarith
  have hm := le_of_not_gt hl
  simp only [side,sideSlot,hm,and_true,hz,hl,if_false]
  by_cases h : p = 2
  · rw [if_pos h, if_pos h, if_pos h]
    apply le_trans (mul_le_mul_of_nonneg_left (value_two j m hm) (by norm_num : (0:ℝ) ≤ 4))
    unfold valueTwo evenSlot
    dsimp only
    split_ifs <;> first | contradiction | linarith
  · simp only [h,if_false,ordinarySlot,hz,hl,if_true,Bool.false_eq_true]
    linarith only [good_weight j (show 3 ≤ (m:ℝ) by exact_mod_cast hm)]

theorem three_four (m : ℕ) (hm : m = 0 ∨ 3 ≤ m) :
    4 * testThree m ≤ threeSlot m true + 3 * threeSlot m false := by
  apply le_trans (mul_le_mul_of_nonneg_left (value_three m hm) (by norm_num : (0:ℝ) ≤ 4))
  unfold threeSlot valueThree
  split_ifs <;> first | contradiction | linarith

end Twelve
