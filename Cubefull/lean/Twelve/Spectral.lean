import Twelve.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
namespace Twelve
open Finset

/-- Zero-weight two-slot estimate for order two at 3.
Each upper reading receives 1/3 of its original weight. -/
def joint (l : ℝ) : ℝ :=
  ((1/4)*min 0 ((2-4*l)/3) - (5/12)*l)/(3/2)

theorem joint_formula (l : ℝ) :
    joint l = -5*l/18 + min 0 ((1-2*l)/9) := by
  unfold joint
  by_cases h : (2-4*l)/3 ≤ 0
  · rw [min_eq_right h, min_eq_right (by linarith)]
    ring
  · rw [min_eq_left (le_of_not_ge h), min_eq_left (by linarith)]
    ring

/-- A bound before integration. t is the nonnegative loss of the lower
pair of layers, u the combined upper contribution before division by 3.
Only l ≥ 1 is needed. The truncation 1 ∧ 3t is the Frobenius valuation bound. -/
theorem paired_pivots {l t u : ℝ} (h₁ : 1 ≤ l) (ht : 0 ≤ t) (hl : t ≤ l)
    (hu : min 1 (3*t) + min 0 (-t + min 1 (3*t)) ≤ u) :
    min 0 ((2-4*l)/3) ≤ -t + u/3 := by
  by_cases h : 3*t ≤ 1
  · rw [min_eq_right h, min_eq_left (by linarith)] at hu
    exact (min_le_left _ _).trans (by linarith)
  · rw [min_eq_left (by linarith : 1 ≤ 3*t)] at hu
    by_cases h' : t ≤ 1
    · rw [min_eq_left (by linarith)] at hu
      exact (min_le_right _ _).trans (by linarith)
    · rw [min_eq_right (by linarith)] at hu
      exact (min_le_right _ _).trans (by linarith)

end Twelve
