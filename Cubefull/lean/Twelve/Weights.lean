import Twelve.Scaling
import Twelve.Local

/-! # Concrete admissible frequency weights for the local lower estimates

The implications below concern the numerical depths (c,d). Realization of
the depths in a p-adic chart is a separate question. -/
namespace Twelve
noncomputable section

def flagPrice (j : Bool) : ℝ := if j then S₁ else S₀
def baseWeight (j : Bool) : ℝ := if j then 1.04 else 1.36
def stepWeight (j : Bool) : ℝ := if j then 0.37 else 0.48
def goodWeight (j : Bool) (m : ℝ) : ℝ := baseWeight j + (m-3)*stepWeight j

theorem good_weight (j : Bool) {m : ℝ} (hm : 3 ≤ m) :
    goodTest j m ≤ gain (flagPrice j) m (m-1) (goodWeight j m) := by
  have aux := gain_add_scaled (flagPrice j) (c:=3) (d:=2) (w:=baseWeight j)
    (c':=1) (d':=1) (w':=stepWeight j)
    (by cases j <;> norm_num [baseWeight]) (by cases j <;> norm_num [baseWeight])
    (by norm_num) (by cases j <;> norm_num [baseWeight])
    (by cases j <;> norm_num [stepWeight]) (by cases j <;> norm_num [stepWeight])
    (by norm_num) (by cases j <;> norm_num [stepWeight]) (sub_nonneg.mpr hm)
  rw [show (3:ℝ)+(m-3)*1 = m by ring, show (2:ℝ)+(m-3)*1 = m-1 by ring] at aux
  cases j <;> exact aux

theorem good_weight_integral (j : Bool) {m : ℝ} (hm : 3 ≤ m) :
    ∃ w I : ℝ, 0 < w ∧ WeightedIntegral (envelope m (m-1) w) 1 4 I ∧
      goodTest j m ≤ (2/3)*(I-flagPrice j*w) := by
  have hc : 0 < goodWeight j m ∧ goodWeight j m ≤ m-1 ∧ m-1 ≤ 4*goodWeight j m := by
    cases j <;> norm_num [goodWeight,baseWeight,stepWeight] <;>
      exact ⟨by linarith,by linarith,by linarith⟩
  refine ⟨_,_,hc.1,gain_integral (flagPrice j) hc.1 hc.2.1 (show m-1 ≤ m by linarith)
    hc.2.2,?_⟩
  linarith [good_weight j hm]

def valueTwo (j : Bool) (m : ℕ) : ℝ :=
  let s := flagPrice j
  if m = 3 then gain s (7/4) (1/2) (if j then 0.27 else 0.5) else
  if m = 4 then gain s 2 2 (2*stepWeight j) else
    (gain s (m-2) (m-3) (goodWeight j (m-2)) +
      3 * gain s 2 (4/3) ((2/3)*baseWeight j))/4

theorem value_two (j : Bool) (m : ℕ) (hm : 3 ≤ m) :
    testTwo j m ≤ valueTwo j m := by
  unfold testTwo valueTwo
  dsimp only
  split
  · cases j <;> exact le_rfl
  split
  · have aux := gain_scale (flagPrice j) 1 1 (stepWeight j) (by norm_num : (0:ℝ)<2)
    rw [mul_one] at aux
    rw [aux]
    cases j <;> exact le_rfl
  have aux := gain_scale (flagPrice j) 3 2 (baseWeight j) (by norm_num : (0:ℝ)<2/3)
  rw [show (2:ℝ)/3*3 = 2 by norm_num,show (2:ℝ)/3*2 = 4/3 by norm_num] at aux
  have h5 : (5:ℝ) ≤ m := by exact_mod_cast (show 5 ≤ m by omega)
  have H := good_weight j (show (3:ℝ) ≤ (m:ℝ)-2 by linarith)
  rw [show (m:ℝ)-2-1 = m-3 by ring] at H
  have b : gain (flagPrice j) 3 2 (baseWeight j) = base j := by cases j <;> rfl
  rw [aux,b]
  linarith

def valueThree (m : ℕ) : ℝ :=
  if m = 0 then joint 1 else
    (gain S₀ (m-3/2) (m-5/2) (0.5+(m-3)*0.48) + 1/2) / 4 + 3/4 * joint (7/6)

theorem value_three (m : ℕ) (hm : m = 0 ∨ 3 ≤ m) :
    testThree m ≤ valueThree m := by
  rcases hm with rfl|hm
  · exact le_rfl
  have h3 : (3:ℝ) ≤ m := by exact_mod_cast hm
  have aux := gain_add_scaled S₀ (c:=3/2) (d:=1/2) (w:=0.5)
    (c':=1) (d':=1) (w':=0.48) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (sub_nonneg.mpr h3)
  rw [show (3:ℝ)/2+(m-3)*1 = m-3/2 by ring, show (1:ℝ)/2+(m-3)*1 = m-5/2 by ring] at aux
  simp only [testThree, valueThree, if_neg (by omega : m ≠ 0), inc, Bool.false_eq_true, if_false]
  linarith

end
end Twelve
