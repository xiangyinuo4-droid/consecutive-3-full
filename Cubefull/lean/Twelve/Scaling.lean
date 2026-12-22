import Twelve.Integral

/-! # Passing the local inequalities through the weighted integral -/
namespace Twelve
noncomputable section

variable {f g h : ℝ → ℝ} {a b δ S I J K r : ℝ}

theorem WeightedSum.super (hS : WeightedSum f δ a b S) (ha : 0 < a)
    (hfg : ∀ x, g x + h x ≤ f x) :
    ∃ L R, WeightedSum g δ a b L ∧ WeightedSum h δ a b R ∧ L+R ≤ S := by
  induction hS with
  | @box x y t h₁ h₂ h₃ =>
    refine ⟨_,_,.box h₁ h₂ h₃,.box h₁ h₂ h₃,?_⟩
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (hfg t)
      (sub_nonneg.mpr (one_div_le_one_div_of_le ha h₁))
  | join left _ il ir =>
    obtain ⟨_,_,hL,hR,h'⟩ := il ha
    obtain ⟨_,_,hL',hR',h''⟩ := ir (ha.trans_le left.bounds)
    exact ⟨_,_,hL.join hL',hR.join hR',by linarith⟩

theorem WeightedIntegral.super (ha : 0 < a) (hab : a ≤ b)
    (hf : WeightedIntegral f a b I) (hg : WeightedIntegral g a b J)
    (hh : WeightedIntegral h a b K) (hfg : ∀ x, g x + h x ≤ f x) :
    J + K ≤ I := by
  by_contra! hn
  have he : 0 < (J+K-I)/3 := by linarith
  obtain ⟨x,hx,h₁⟩ := hf _ he
  obtain ⟨y,hy,h₂⟩ := hg _ he
  obtain ⟨z,hz,h₃⟩ := hh _ he
  have hp := lt_min (lt_min hx hy) hz
  obtain ⟨S,hS⟩ := sums_exist f hab hp
  obtain ⟨L,R,hL,hR,hb⟩ := hS.super ha hfg
  have hu := (abs_lt.mp (h₁ _ hp ((min_le_left _ _).trans (min_le_left _ _)) S hS)).2
  have hv := (abs_lt.mp (h₂ _ hp ((min_le_left _ _).trans (min_le_right _ _)) L hL)).1
  have hw := (abs_lt.mp (h₃ _ hp (min_le_right _ _) R hR)).1
  linarith

theorem gain_superadd (s : ℝ) {c d w c' d' w' : ℝ}
    (hw : 0 < w) (hwd : w ≤ d) (hdc : d ≤ c) (hd : d ≤ 4*w)
    (hw' : 0 < w') (hwd' : w' ≤ d') (hdc' : d' ≤ c') (hd' : d' ≤ 4*w') :
    gain s c d w + gain s c' d' w' ≤ gain s (c+c') (d+d') (w+w') := by
  have big := gain_integral s (add_pos hw hw') (add_le_add hwd hwd') (add_le_add hdc hdc')
    (by linarith)
  have aux := big.super zero_lt_one (by norm_num) (gain_integral s hw hwd hdc hd)
    (gain_integral s hw' hwd' hdc' hd') (envelope_superadd c d w c' d' w')
  linarith

theorem gain_scale (s c d w : ℝ) (hr : 0 < r) :
    gain s (r*c) (r*d) (r*w) = r*gain s c d w := by
  unfold gain
  simp only [show 2*(r*c)-r*d = r*(2*c-d) by ring, mul_div_mul_left _ _ hr.ne']
  ring

theorem gain_add_scaled (s : ℝ) {c d w c' d' w' : ℝ}
    (hw : 0 < w) (hwd : w ≤ d) (hdc : d ≤ c) (hd : d ≤ 4*w)
    (hw' : 0 < w') (hwd' : w' ≤ d') (hdc' : d' ≤ c') (hd' : d' ≤ 4*w')
    (hr : 0 ≤ r) :
    gain s c d w + r*gain s c' d' w' ≤
      gain s (c+r*c') (d+r*d') (w+r*w') := by
  rcases hr.eq_or_lt with h|h
  · simp [← h]
  rw [← gain_scale s c' d' w' h]
  apply gain_superadd s hw hwd hdc hd (mul_pos h hw')
    (mul_le_mul_of_nonneg_left hwd' hr) (mul_le_mul_of_nonneg_left hdc' hr)
  linarith [mul_le_mul_of_nonneg_left hd' hr]

end
end Twelve
