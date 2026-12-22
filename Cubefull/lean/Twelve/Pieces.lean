import Twelve.Table
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Pointwise estimates and endpoint algebra for the three pieces

No assertion about interval integrals is postulated here. These lemmas give the
three pieces, their endpoints, and the equality obtained by evaluating the
primitives at each endpoint. -/
namespace Twelve

noncomputable def envelope (c d w z : ℝ) : ℝ :=
  min (min (w*z) d) (2*c-w*z)

theorem envelope_superadd (c d w c' d' w' z : ℝ) :
    envelope c d w z + envelope c' d' w' z ≤
    envelope (c+c') (d+d') (w+w') z := by
  unfold envelope
  have aux (a b e : ℝ) : min (min a b) e ≤ a ∧ min (min a b) e ≤ b ∧ min (min a b) e ≤ e :=
    ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  obtain ⟨a,b,e⟩ := aux (w*z) d (2*c-w*z)
  obtain ⟨a',b',e'⟩ := aux (w'*z) d' (2*c'-w'*z)
  refine le_min (le_min ?_ ?_) ?_ <;> linarith

theorem envelope_homog (c d w z : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    envelope (r*c) (r*d) (r*w) z = r * envelope c d w z := by
  unfold envelope
  rw [mul_min_of_nonneg _ _ hr, mul_min_of_nonneg _ _ hr]
  congr 2 <;> ring

theorem cut_order {c d w : ℝ} (hw : 0 < w) (hwd : w ≤ d)
    (hdc : d ≤ c) (hd : d ≤ 4*w) :
    1 ≤ d/w ∧ d/w ≤ min 4 ((2*c-d)/w) ∧ min 4 ((2*c-d)/w) ≤ 4 := by
  exact ⟨(le_div_iff₀ hw).mpr (by simpa),
    le_min ((div_le_iff₀ hw).mpr hd) ((div_le_div_iff_of_pos_right hw).mpr (by linarith)),
    min_le_left _ _⟩

theorem first_piece {c d w z : ℝ} (hw : 0 < w) (hdc : d ≤ c)
    (h : z ≤ d/w) : envelope c d w z = w*z := by
  have h' := (le_div_iff₀ hw).mp h
  unfold envelope
  rw [min_eq_left (show w*z ≤ d by linarith), min_eq_left (by linarith)]

theorem middle_piece {c d w z : ℝ} (hw : 0 < w)
    (hl : d/w ≤ z) (hu : z ≤ min 4 ((2*c-d)/w)) :
    envelope c d w z = d := by
  have h := (div_le_iff₀ hw).mp hl
  have h' := (le_div_iff₀ hw).mp (hu.trans (min_le_right _ _))
  unfold envelope
  rw [min_eq_right (show d ≤ w*z by linarith), min_eq_left (by linarith)]

-- The interval is taken open at 4. A clipped second cut can leave an empty piece.
theorem last_piece {c d w z : ℝ} (hw : 0 < w) (hdc : d ≤ c)
    (hl : min 4 ((2*c-d)/w) ≤ z) (hu : z < 4) :
    envelope c d w z = 2*c-w*z := by
  have h := (div_le_iff₀ hw).mp ((min_le_iff.mp hl).resolve_left (not_le_of_gt hu))
  exact min_eq_right (le_min (by linarith) (by linarith))

theorem endpoint_sum {s c d w : ℝ} (hw : 0 < w) (hwd : w ≤ d)
    (hdc : d ≤ c) (hd : d ≤ 4*w) :
    let p := d/w
    let q := min 4 ((2*c-d)/w)
    gain s c d w =
      (2/3) * ((w * Real.log p - w * Real.log 1) +
        (d/p - d/q) + (2*c/q - 2*c/4 - w * (Real.log 4 - Real.log q)) - s*w) := by
  obtain ⟨h₁,h₂,_⟩ := cut_order hw hwd hdc hd
  have hp : 0 < d/w := lt_of_lt_of_le zero_lt_one h₁
  have hq := hp.trans_le h₂
  have he : d / (d/w) = w := by
    field_simp [hw.ne', (lt_of_lt_of_le hw hwd).ne']
  simp only [gain, Real.log_one, Real.log_div (mul_pos hp hq).ne' (show (4:ℝ) ≠ 0 by norm_num),
    Real.log_mul hp.ne' hq.ne', he]
  ring

end Twelve
