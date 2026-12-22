import Twelve.Pieces
import Mathlib.Tactic.Positivity

/-! # The two-layer gain as an actual weighted Riemann integral

The test allows tags at distance ≤ δ from *both* endpoints, even outside
the corresponding subinterval. This is stronger than the usual mesh test,
and lets us split a tagged interval anywhere without changing its tag.
The positive measure of [a,b] is 1/a−1/b, i.e. dz/z². -/
namespace Twelve
noncomputable section
open Real

inductive WeightedSum (f : ℝ → ℝ) (δ : ℝ) : ℝ → ℝ → ℝ → Prop
  | box {a b t : ℝ} (hab : a ≤ b) (ltag : b-δ ≤ t) (utag : t ≤ a+δ) :
      WeightedSum f δ a b (f t * (1/a - 1/b))
  | join {a b c L R : ℝ} (left : WeightedSum f δ a b L) (right : WeightedSum f δ b c R) :
      WeightedSum f δ a c (L+R)

variable {f : ℝ → ℝ} {a b c δ t I J S K : ℝ}

theorem WeightedSum.bounds (h : WeightedSum f δ a b S) : a ≤ b := by
  induction h with
  | box h _ _ => exact h
  | join _ _ h k => exact h.trans k

theorem WeightedSum.split (h : WeightedSum f δ a b S) (ha : a ≤ c) (hb : c ≤ b) :
    ∃ L R, WeightedSum f δ a c L ∧ WeightedSum f δ c b R ∧ S = L+R := by
  induction h with
  | box h l u =>
    exact ⟨_,_,.box ha (by linarith) u, .box hb l (by linarith), by ring⟩
  | @join x y z L R left right il ir =>
    rcases le_total c y with le|ge
    · obtain ⟨p,q,hp,hq,he⟩ := il ha le
      exact ⟨_,_,hp,hq.join right,by rw [he,add_assoc]⟩
    · obtain ⟨p,q,hp,hq,he⟩ := ir ge hb
      exact ⟨_,_,left.join hp,hq,by rw [he,add_assoc]⟩

theorem sums_exist (f : ℝ → ℝ) (ha : a ≤ b) (hd : 0 < δ) :
    ∃ S, WeightedSum f δ a b S := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/δ)
  have h : b-a ≤ n*δ := ((div_lt_iff₀ hd).mp hn).le
  clear hn
  induction n generalizing a with
  | zero =>
    simp at h
    exact ⟨_,WeightedSum.box (t:=a) ha (by linarith) (by linarith)⟩
  | succ n ih =>
    rw [Nat.cast_add_one] at h
    by_cases h' : a+δ ≤ b
    · obtain ⟨_,H⟩ := ih h' (by linarith)
      exact ⟨_,(WeightedSum.box (t:=a) (by linarith : a ≤ a+δ) (by linarith)
        (by linarith)).join H⟩
    · exact ⟨_,WeightedSum.box (t:=a) ha (by linarith) (by linarith)⟩

def WeightedIntegral (f : ℝ → ℝ) (a b I : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ δ : ℝ, 0 < δ → δ ≤ η →
    ∀ S, WeightedSum f δ a b S → |S-I| < ε

theorem WeightedIntegral.unique (ha : a ≤ b) (h : WeightedIntegral f a b I)
    (k : WeightedIntegral f a b J) : I = J := by
  by_contra ne
  have he : 0 < |I-J|/2 := by have := sub_ne_zero.mpr ne; positivity
  obtain ⟨x,hx,h₁⟩ := h _ he
  obtain ⟨y,hy,h₂⟩ := k _ he
  have hm := lt_min hx hy
  obtain ⟨S,hS⟩ := sums_exist f ha hm
  have hu := h₁ _ hm (min_le_left _ _) S hS
  have hv := h₂ _ hm (min_le_right _ _) S hS
  linarith [abs_sub_le I S J, abs_sub_comm S I]

private def Bound (f : ℝ → ℝ) (a b I K : ℝ) : Prop :=
  ∀ ⦃δ S⦄, WeightedSum f δ a b S → |S-I| ≤ K*δ*(1/a-1/b)

private theorem Bound.join (hl : Bound f a c I K) (hr : Bound f c b J K)
    (ha : a ≤ c) (hb : c ≤ b) : Bound f a b (I+J) K := by
  intro δ S h
  obtain ⟨L,R,hL,hR,rfl⟩ := h.split ha hb
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans (by linarith [hl hL, hr hR])

private theorem Bound.limit (h : Bound f a b I K) (ha : 0 < a) (hab : a ≤ b)
    (hk : 0 ≤ K) : WeightedIntegral f a b I := by
  intro ε he
  have hm := sub_nonneg.mpr (one_div_le_one_div_of_le ha hab)
  have hc : 0 < K*(1/a-1/b)+1 := by positivity
  refine ⟨_,div_pos he hc,?_⟩
  intro δ hd hu S hs
  have hu' := (le_div_iff₀ hc).mp hu
  exact lt_of_le_of_lt (h hs) (by linarith)

private theorem log_bounds {x y : ℝ} (hx : 0 < x) (h : x ≤ y) :
    x*(1/x-1/y) ≤ log y - log x ∧ log y - log x ≤ y*(1/x-1/y) := by
  have hy := hx.trans_le h
  have h' := div_pos hy hx
  rw [← Real.log_div hy.ne' hx.ne']
  constructor
  · apply le_trans _ (Real.one_sub_inv_le_log_of_pos h')
    rw [inv_div]
    exact le_of_eq (by field_simp; ring)
  · apply le_trans (Real.log_le_sub_one_of_pos h')
    exact le_of_eq (by field_simp; ring)

private theorem Bound.affine {m d : ℝ} (ha : 0 < a)
    (hf : ∀ x, a ≤ x → x < b → f x = m*x+d)
    (hfb : ∀ x, a ≤ x → x < b → f b = m*b+d)
    (lip : ∀ t x e, x-e ≤ t → t ≤ x+e → |f t - f x| ≤ K*e) :
    Bound f a b (m*(log b-log a) + d*(1/a-1/b)) K := by
  intro δ S hs
  induction hs with
  | @box x y t h h₁ h₂ =>
    rcases h.eq_or_lt with rfl|h'
    · simp
    have hx := abs_le.mp (lip t x δ (by linarith) h₂)
    have hy := abs_le.mp (lip t y δ h₁ (by linarith))
    rw [hf x le_rfl h'] at hx
    rw [hfb x le_rfl h'] at hy
    obtain ⟨l,u⟩ := log_bounds ha h
    have hz := sub_nonneg.mpr (one_div_le_one_div_of_le ha h)
    have xl := mul_le_mul_of_nonneg_right hx.1 hz
    have xu := mul_le_mul_of_nonneg_right hx.2 hz
    have yl := mul_le_mul_of_nonneg_right hy.1 hz
    have yu := mul_le_mul_of_nonneg_right hy.2 hz
    rcases le_total 0 m with hm|hm
    · have hL := mul_le_mul_of_nonneg_left l hm
      have hU := mul_le_mul_of_nonneg_left u hm
      rw [abs_le]
      constructor <;> linarith
    · have hL := mul_le_mul_of_nonpos_left l hm
      have hU := mul_le_mul_of_nonpos_left u hm
      rw [abs_le]
      constructor <;> linarith
  | @join x y z L R left right il ir =>
    have h₁ := left.bounds
    have h₂ := right.bounds
    have hL := il ha (fun t ht hu => hf _ ht (hu.trans_le h₂)) (by
      intro t ht hu
      rcases h₂.eq_or_lt with rfl|h
      · exact hfb t ht hu
      · exact hf y h₁ h)
    have hR := ir (ha.trans_le h₁) (fun t ht => hf _ (h₁.trans ht))
      (fun t ht => hfb t (h₁.trans ht))
    let v := m*(log y-log x)+d*(1/x-1/y)
    let w := m*(log z-log y)+d*(1/y-1/z)
    rw [show m*(log z-log x)+d*(1/x-1/z) = v+w from by unfold v w; ring,
      add_sub_add_comm]
    apply (abs_add_le _ _).trans
    unfold v w
    linarith

private theorem envelope_le {w : ℝ} (hw : 0 ≤ w) (c d x y e : ℝ)
    (h : y-e ≤ x) (h' : x ≤ y+e) :
    envelope c d w x ≤ envelope c d w y + w*e := by
  have hh := mul_le_mul_of_nonneg_left h hw
  have hh' := mul_le_mul_of_nonneg_left h' hw
  have hn : 0 ≤ w*e := mul_nonneg hw (by linarith)
  unfold envelope
  rw [← min_add_add_right, ← min_add_add_right]
  exact min_le_min (min_le_min (by linarith) (by linarith)) (by linarith)

theorem envelope_lipschitz {w : ℝ} (hw : 0 ≤ w) (c d x y e : ℝ)
    (h : y-e ≤ x) (h' : x ≤ y+e) :
    |envelope c d w x - envelope c d w y| ≤ w*e := by
  rw [abs_le]
  constructor <;> linarith [envelope_le hw c d x y e h h',
    envelope_le hw c d y x e (by linarith) (by linarith)]

theorem gain_integral (s : ℝ) {c d w : ℝ} (hw : 0 < w) (hwd : w ≤ d)
    (hdc : d ≤ c) (hd : d ≤ 4*w) :
    WeightedIntegral (envelope c d w) 1 4 ((3/2)*gain s c d w + s*w) := by
  let p := d/w
  let q := min 4 ((2*c-d)/w)
  obtain ⟨h₁,h₂,h₃⟩ := cut_order hw hwd hdc hd
  have hp : 0 < p := zero_lt_one.trans_le h₁
  have hq : 0 < q := hp.trans_le h₂
  have hlip := envelope_lipschitz hw.le c d
  have A := Bound.affine (m:=w) (d:=0) (a:=1) (b:=p) zero_lt_one
    (by intro z _ hz; simp [first_piece hw hdc (show z ≤ d/w from hz.le)])
    (by intro z _ _; simp [first_piece hw hdc (z:=p) le_rfl]) hlip
  have B := Bound.affine (m:=0) (d:=d) (a:=p) (b:=q) hp
    (by intro z hz hu; simp [middle_piece hw (show d/w ≤ z from hz) (show z ≤ q from hu.le)])
    (by intro z _ _; simp [middle_piece hw (show d/w ≤ q from h₂) le_rfl]) hlip
  have C := Bound.affine (m:= -w) (d:=2*c) (a:=q) (b:=4) hq
    (by intro z hz hu; rw [last_piece hw hdc hz hu]; ring)
    (by
      intro z hz hu
      have h : q < 4 := hz.trans_lt hu
      have hi := (min_lt_iff.mp h).resolve_left (lt_irrefl _)
      have ht := (div_lt_iff₀ hw).mp hi
      unfold envelope
      rw [min_eq_right (show 2*c-w*4 ≤ min (w*4) d from le_min (by linarith) (by linarith))]
      ring) hlip
  have E := ((A.join B h₁ h₂).join C (h₁.trans h₂) h₃).limit zero_lt_one (by norm_num) hw.le
  convert E using 1
  rw [endpoint_sum hw hwd hdc hd]
  unfold p q
  ring

theorem gain_eq_of_integral {c d w : ℝ} (s : ℝ)
    (hw : 0 < w) (hwd : w ≤ d) (hdc : d ≤ c) (hd : d ≤ 4*w)
    (h : WeightedIntegral (envelope c d w) 1 4 I) :
    gain s c d w = (2/3)*(I-s*w) := by
  have eq := h.unique (by norm_num) (gain_integral s hw hwd hdc hd)
  linarith

end
end Twelve
