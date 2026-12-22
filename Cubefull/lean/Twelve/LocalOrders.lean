import Twelve.Cover

/-!
Elementary valuation computations at 2 and 3 for the new cover.
No value assigned to 0 is used. In particular, `Holds` excludes 0
and `Deep` admits it without restrictions. This module does not assume
the existence of a Fontaine lifting operator.
-/

namespace Twelve

/-- Normalizations v(2) = 1 or v(3) = 1 are local hypotheses, never simultaneous. -/
structure LocalOrder (K : Type*) [Field K] where
  v : K → ℝ
  mul : ∀ {a b : K}, a ≠ 0 → b ≠ 0 → v (a*b) = v a + v b
  add : ∀ {a b : K}, a ≠ 0 → b ≠ 0 → a+b ≠ 0 → min (v a) (v b) ≤ v (a+b)

namespace LocalOrder

variable {K : Type*} [Field K] (ν : LocalOrder K)

def Holds (x : K) (d : ℝ) : Prop := x ≠ 0 ∧ ν.v x = d

def Deep (x : K) (d : ℝ) : Prop := x = 0 ∨ d ≤ ν.v x

theorem unitOrder : ν.v 1 = 0 := by
  have h := ν.mul (one_ne_zero : (1:K) ≠ 0) one_ne_zero
  rw [one_mul] at h
  linarith

theorem neg (a : K) : ν.v (-a) = ν.v a := by
  by_cases h : a = 0
  · simp [h]
  have q := ν.mul (neg_ne_zero.mpr h) (neg_ne_zero.mpr h)
  rw [neg_mul_neg, ν.mul h h] at q
  linarith

theorem add_small {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (h : ν.v a < ν.v b) :
    ν.Holds (a+b) (ν.v a) := by
  have ne : a+b ≠ 0 := by
    intro hz
    have he : a = -b := eq_neg_of_add_eq_zero_left hz
    rw [he, ν.neg] at h
    exact lt_irrefl _ h
  refine ⟨ne, le_antisymm ?_ ?_⟩
  · have hs : a + b + -b = a := by ring
    have hh := ν.add ne (neg_ne_zero.mpr hb) (by rwa [hs])
    rw [hs, ν.neg, min_le_iff] at hh
    exact hh.resolve_right (not_le.mpr h)
  · simpa only [min_eq_left h.le] using ν.add ha hb ne

theorem lower_add {a b : K} {d : ℝ} (ha : ν.Deep a d) (hb : ν.Deep b d) :
    ν.Deep (a+b) d := by
  by_cases h : a = 0
  · simpa [h] using hb
  by_cases k : b = 0
  · simpa [k] using ha
  by_cases e : a+b = 0
  · exact Or.inl e
  exact Or.inr ((le_min (ha.resolve_left h) (hb.resolve_left k)).trans (ν.add h k e))

theorem preserve {a b : K} {d e : ℝ} (ha : ν.Holds a d) (hb : ν.Deep b e) (hlt : d < e) :
    ν.Holds (a+b) d := by
  by_cases h : b = 0
  · simpa [h] using ha
  have h' := ν.add_small ha.1 h (ha.2 ▸ hlt.trans_le (hb.resolve_left h))
  rwa [ha.2] at h'

theorem quotient {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    ν.v (a/b) = ν.v a - ν.v b := by
  have h := ν.mul (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ _ hb] at h
  linarith

theorem power {x : K} (h : x ≠ 0) (m : ℕ) : ν.v (x^m) = m * ν.v x := by
  induction m with
  | zero => simp [ν.unitOrder]
  | succ m ih =>
    rw [pow_succ, ν.mul (pow_ne_zero _ h) h, ih]
    push_cast
    ring

theorem sub_large {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (h : ν.v b < ν.v a) :
    ν.Holds (a-b) (ν.v b) := by
  have h' := ν.add_small (neg_ne_zero.mpr hb) ha (by rwa [ν.neg])
  rwa [ν.neg, add_comm, ← sub_eq_add_neg] at h'

variable [CharZero K]

theorem order4 : ν.v 4 = 2 * ν.v 2 := by
  rw [show (4:K) = 2^2 by norm_num, ν.power (by norm_num)]
  norm_num

/-- The root depth in the even, exact order-three case. -/
theorem root_two {c t : K} (hv : ν.v 2 = 1) (hc : ν.Holds c 1)
    (he : t*(t+4)^3 = c*(1+t)^3) :
    ν.Holds t (1/4) ∧ ν.Holds (t+4) (1/4) ∧ ν.Holds (1+t) 0 := by
  have ht : t ≠ 0 := by
    rintro rfl
    exact hc.1 (by simpa using he.symm)
  have h1t : 1+t ≠ 0 := by
    intro h
    have : t = -1 := by linear_combination h
    rw [this] at he
    norm_num at he
  have ht4 : t+4 ≠ 0 := by
    intro h
    have hne := mul_ne_zero hc.1 (pow_ne_zero 3 h1t)
    rw [← he, h] at hne
    simp at hne
  have hval := congrArg ν.v he
  rw [ν.mul ht (pow_ne_zero 3 ht4), ν.mul hc.1 (pow_ne_zero 3 h1t),
    ν.power ht4, ν.power h1t, hc.2] at hval
  norm_num at hval
  have h4 : ν.v 4 = 2 := by rw [ν.order4,hv]; norm_num
  have hlt : ν.v t < ν.v 4 := by
    apply lt_of_not_ge; intro hg
    have hl := ν.add ht (by norm_num) ht4
    rw [min_eq_right hg] at hl
    have hh := (ν.add_small (a:=1) one_ne_zero ht (by rw [ν.unitOrder]; linarith)).2
    rw [ν.unitOrder] at hh
    linarith
  have h4t := (ν.add_small ht (by norm_num) hlt).2
  have hp : 0 < ν.v t := by
    apply lt_of_not_ge; intro hg
    have hl := ν.add (a:=1) one_ne_zero ht h1t
    rw [ν.unitOrder, min_eq_right hg] at hl
    linarith
  have h1 := (ν.add_small (a:=1) one_ne_zero ht (by rwa [ν.unitOrder])).2
  rw [ν.unitOrder] at h1
  exact ⟨⟨ht, by linarith⟩, ⟨ht4, by linarith⟩, h1t, h1⟩

/-- Full fibre specialization: v(t)=1/4, derivative valuation 1, contact 7/4. -/
theorem two_three {a b x : K} (hv : ν.v 2 = 1)
    (ha : ν.Holds a 3) (hb : b ≠ 0)
    (hs : (a-b)^2 = 1) (hf : Cover.Fibre a b x) :
    let t := 4 / (x-1)
    let c := 16 / ((a-b)*a)
    ν.Holds t (1/4) ∧ ν.Holds ((Cover.twoPoly c).derivative.eval t) 1 ∧
      ν.Holds (x-1) (7/4) := by
  let t := 4 / (x-1)
  let c := 16 / ((a-b)*a)
  have hsg : a-b ≠ 0 := by intro he; simp [he] at hs
  have hsg0 : ν.v (a-b) = 0 := by
    have hpow := ν.power hsg 2
    rw [hs, ν.unitOrder] at hpow
    norm_num at hpow
    linarith
  have h4 : ν.v 4 = 2 := by rw [ν.order4,hv]; norm_num
  have h16 : ν.v 16 = 4 := by
    rw [show (16:K) = 4^2 by norm_num, ν.power (by norm_num), h4]
    norm_num
  have h3 : ν.v 3 = 0 := by
    have he := (ν.add_small (a:=1) (b:=2) one_ne_zero (by norm_num)
      (by rw [ν.unitOrder,hv]; norm_num)).2
    rw [ν.unitOrder] at he
    norm_num at he
    exact he
  have hc : ν.Holds c 1 := by
    have hn := mul_ne_zero hsg ha.1
    refine ⟨div_ne_zero (by norm_num) hn, ?_⟩
    unfold c
    rw [ν.quotient (by norm_num) hn, ν.mul hsg ha.1, hsg0, ha.2, h16]
    norm_num
  obtain ⟨ht,h4t,h1t⟩ := ν.root_two (t:=t) hv hc (Cover.at_two_order_three ha.1 hb hs hf)
  have ht1 : ν.Holds (t+1) 0 := by rw [add_comm]; exact h1t
  have hA : ν.Holds (4*(t+1)*(t+4)^2) (5/2) := by
    have hn := mul_ne_zero (by norm_num : (4:K) ≠ 0) ht1.1
    refine ⟨mul_ne_zero hn (pow_ne_zero _ h4t.1), ?_⟩
    rw [ν.mul hn (pow_ne_zero _ h4t.1), ν.mul (by norm_num) ht1.1, ν.power h4t.1,
      h4, ht1.2, h4t.2]
    norm_num
  have hB : ν.Holds (3*c*(1+t)^2) 1 := by
    have hn := mul_ne_zero (by norm_num : (3:K) ≠ 0) hc.1
    refine ⟨mul_ne_zero hn (pow_ne_zero _ h1t.1), ?_⟩
    rw [ν.mul hn (pow_ne_zero _ h1t.1), ν.mul (by norm_num) hc.1, ν.power h1t.1,
      h3, hc.2, h1t.2]
    norm_num
  refine ⟨ht, ?_, ?_⟩
  · dsimp only
    rw [Cover.deriv_twoPoly]
    have hd := ν.sub_large hA.1 hB.1 (by rw [hA.2, hB.2]; norm_num)
    rwa [hB.2] at hd
  · have hn := sub_ne_zero.mpr (Cover.avoid ha.1 hb hs hf).2.1
    refine ⟨hn,?_⟩
    have he := ht.2
    unfold t at he
    rw [ν.quotient (by norm_num) hn,h4] at he
    linarith

theorem order2_at_three (hv : ν.v 3 = 1) : ν.v 2 = 0 := by
  have h := (ν.sub_large (a:=3) (b:=1) (by norm_num) one_ne_zero
    (by rw [ν.unitOrder,hv]; norm_num)).2
  rwa [ν.unitOrder, show (3:K)-1=2 by norm_num] at h

/-- Every correction to 3 in this coefficient lies at depth at least two.
This statement does not assign any valuation to a possibly vanishing sum. -/
theorem three_coefficient {y : K} (hv : ν.v 3 = 1)
    (hy : y ≠ 0) (h : 1 ≤ ν.v y) :
    ν.Holds (3+3*y/(3*y-4)-3*y/(3*y-2)-3*y/(y-2)) 1 := by
  have h2 := ν.order2_at_three hv
  have h4 : ν.v 4 = 0 := by rw [ν.order4,h2]; norm_num
  have h3y := mul_ne_zero (by norm_num : (3:K) ≠ 0) hy
  have hy' := ν.mul (by norm_num : (3:K) ≠ 0) hy
  have h34 := ν.sub_large h3y (by norm_num : (4:K) ≠ 0) (by linarith)
  have h32 := ν.sub_large h3y (by norm_num : (2:K) ≠ 0) (by linarith)
  have hy2 := ν.sub_large hy (by norm_num : (2:K) ≠ 0) (by linarith)
  have hA : ν.Deep (3*y/(3*y-4)) 2 :=
    Or.inr (by rw [ν.quotient h3y h34.1, h34.2]; linarith)
  have hB : ν.Deep (-(3*y/(3*y-2))) 2 :=
    Or.inr (by rw [ν.neg, ν.quotient h3y h32.1, h32.2]; linarith)
  have hC : ν.Deep (-(3*y/(y-2))) 2 :=
    Or.inr (by rw [ν.neg, ν.quotient h3y hy2.1, hy2.2]; linarith)
  have h3 : ν.Holds 3 1 := ⟨by norm_num,hv⟩
  simp only [sub_eq_add_neg] at hA hB hC ⊢
  exact ν.preserve (ν.preserve (ν.preserve h3 hA (by norm_num)) hB (by norm_num))
    hC (by norm_num)

/-- Nonunit branch at 3. The nonzero denominators and the coefficient
follow from the actual fibre, including its sign. -/
theorem three_nonunit {a b x : K} {m : ℝ} (hv : ν.v 3 = 1)
    (ha : ν.Holds a m) (hm : 3 ≤ m) (hb : ν.Holds b 0)
    (hs : (a-b)^2 = 1) (hf : Cover.Fibre a b x) (hx : 0 < ν.v x) :
    let y := (x+3)/3
    ν.Holds (x-3) 1 ∧ ν.Holds (x+3) (1 + m/3) ∧ ν.Holds y (m/3) ∧
      ν.Holds x 1 ∧ ν.Holds (3+3*y/(3*y-4)-3*y/(3*y-2)-3*y/(y-2)) 1 := by
  obtain ⟨hx0,_,_,hx3,hx3'⟩ := Cover.avoid ha.1 hb.1 hs hf
  have hq := sub_ne_zero.mpr hx3
  have hr : x+3 ≠ 0 := by rwa [← sub_neg_eq_add, sub_ne_zero]
  have h1 := ν.sub_large hx0 (b:=1) one_ne_zero (by rwa [ν.unitOrder])
  have h2 := ν.add_small (a:=1) one_ne_zero hx0 (by rwa [ν.unitOrder])
  rw [add_comm] at h2
  have hn := mul_ne_zero h1.1 (pow_ne_zero 3 hr)
  have hd := mul_ne_zero h2.1 (pow_ne_zero 3 hq)
  have hval := congrArg ν.v hf
  unfold Cover.num Cover.den at hval
  rw [ν.mul hb.1 hn, ν.mul ha.1 hd, ν.mul h1.1 (pow_ne_zero 3 hr),
    ν.mul h2.1 (pow_ne_zero 3 hq), ν.power hr, ν.power hq, h1.2, h2.2,
    ha.2, hb.2, ν.unitOrder] at hval
  norm_num at hval
  have h6 := (ν.sub_large hr hq (by linarith)).2
  rw [show x+3-(x-3)=2*3 by ring, ν.mul (by norm_num) (by norm_num),
    ν.order2_at_three hv, hv] at h6
  have hq' : ν.v (x-3) = 1 := by linarith
  have hr' : ν.v (x+3) = 1 + m/3 := by linarith
  have hy : ν.Holds ((x+3)/3) (m/3) :=
    ⟨div_ne_zero hr (by norm_num), by rw [ν.quotient hr (by norm_num), hr', hv]; ring⟩
  have hX := ν.sub_large hr (b:=3) (by norm_num) (by linarith)
  rw [add_sub_cancel_right,hv] at hX
  exact ⟨⟨hq,hq'⟩, ⟨hr,hr'⟩, hy, hX, ν.three_coefficient hv hy.1 (by rw [hy.2]; linarith)⟩

omit [CharZero K] in
theorem cancel_error {a b : K} {d e : ℝ}
    (ha : ν.Holds a d) (hab : ν.Deep (a*b) e) : ν.Deep b (e-d) := by
  by_cases hb : b = 0
  · exact Or.inl hb
  have h := hab.resolve_left (mul_ne_zero ha.1 hb)
  rw [ν.mul ha.1 hb,ha.2] at h
  exact Or.inr (by linarith)

omit [CharZero K] in
theorem adjust_error {x y : K} {d : ℝ} (hx : ν.Deep x d)
    (he : ν.Deep (x-y) 0) (hd : d ≤ 0) : ν.Deep y d := by
  have herr : ν.Deep (-(x-y)) d := by
    rcases he with h|h
    · exact Or.inl (by rw [h,neg_zero])
    · exact Or.inr (by rw [ν.neg]; linarith)
  have h := ν.lower_add hx herr
  rwa [show x + -(x-y) = y by ring] at h

/-- Apply the first-order polynomial rule at 2. Its consequence is
an explicit input, not an assertion about an unspecified lift. -/
theorem two_bound {a b x dt : K} (hv : ν.v 2 = 1)
    (ha : ν.Holds a 3) (hb : b ≠ 0)
    (hs : (a-b)^2 = 1) (hf : Cover.Fibre a b x) :
    let t := 4 / (x-1)
    let c := 16 / ((a-b)*a)
    ν.Deep ((Cover.twoPoly c).derivative.eval t * dt) 0 →
      ν.Deep dt (-1) ∧ ν.Deep (dt/t) (-5/4) := by
  dsimp only
  intro he
  obtain ⟨ht,hp,_⟩ := ν.two_three hv ha hb hs hf
  have hdt : ν.Deep dt (-1) := by
    simpa only [zero_sub] using ν.cancel_error hp he
  refine ⟨hdt,?_⟩
  by_cases hd : dt = 0
  · exact Or.inl (by rw [hd,zero_div])
  have hx := hdt.resolve_left hd
  exact Or.inr (by rw [ν.quotient hd ht.1, ht.2]; linarith)

/-- If the logarithmic lifts satisfy the displayed integral-error relation
of page 6, the coefficient bound loses exactly one in the inequality. -/
theorem three_bound {y u z : K} (hv : ν.v 3 = 1) (hy : y ≠ 0) (h : 1 ≤ ν.v y)
    (hu : ν.Deep u (-1))
    (he : ν.Deep (u - (3+3*y/(3*y-4)-3*y/(3*y-2)-3*y/(y-2))*z) 0) :
    ν.Deep z (-2) := by
  have h' := ν.adjust_error hu he (by norm_num)
  have hz := ν.cancel_error (ν.three_coefficient hv hy h) h'
  norm_num at hz
  exact hz


/-- At 3, when both inputs are units, q = (a-b)·8(a+b) has order at least 1.
The Newton polygon conclusion follows just by excluding a strictly
dominant term. This also covers q = 0. -/
theorem three_units {q x : K} (hv : ν.v 3 = 1) (hq : ν.Deep q 1)
    (he : x^4 - q*x^3 + 18*x^2 - 27 = 0) :
    ν.Holds x (3/4) := by
  have hx : x ≠ 0 := by intro e; rw [e] at he; norm_num at he
  have h27 : ν.Holds 27 3 := by
    refine ⟨by norm_num, ?_⟩
    rw [show (27:K) = 3^3 by norm_num, ν.power (by norm_num), hv]
    norm_num
  have h18 : ν.v 18 = 2 := by
    rw [show (18:K) = 2*3^2 by norm_num, ν.mul (by norm_num) (by norm_num),
      ν.power (by norm_num), ν.order2_at_three hv, hv]
    norm_num
  have hA : ν.Holds (x^4) (4*ν.v x) :=
    ⟨pow_ne_zero _ hx, by rw [ν.power hx]; norm_num⟩
  have hB : ν.Deep (q*x^3) (1+3*ν.v x) := by
    rcases hq with rfl | h
    · exact Or.inl (by rw [zero_mul])
    by_cases hq' : q = 0
    · exact Or.inl (by rw [hq',zero_mul])
    exact Or.inr (by rw [ν.mul hq' (pow_ne_zero _ hx),ν.power hx]; norm_num; linarith)
  have hC : ν.Deep (18*x^2) (2+2*ν.v x) := by
    exact Or.inr (by rw [ν.mul (by norm_num) (pow_ne_zero _ hx),ν.power hx,h18]; norm_num)
  have negD {z : K} {d : ℝ} (h : ν.Deep z d) : ν.Deep (-z) d := by
    rcases h with h | h
    · exact Or.inl (by rw [h,neg_zero])
    · exact Or.inr (by rwa [ν.neg])
  refine ⟨hx, le_antisymm ?_ ?_⟩
  · apply le_of_not_gt
    intro h
    have hd := (ν.preserve (ν.preserve h27 (negD hC) (by linarith)) hB (by linarith)).2
    rw [show 27 + -(18*x^2) + q*x^3 = x^4 by linear_combination -he, hA.2] at hd
    linarith
  · apply le_of_not_gt
    intro h
    have hd := (ν.preserve (ν.preserve hA (negD hB) (by linarith)) hC (by linarith)).2
    rw [show x^4 + -(q*x^3) + 18*x^2 = 27 by linear_combination he, h27.2] at hd
    linarith


omit [CharZero K] in
theorem nat_integral (n : ℕ) : ν.Deep n 0 := by
  induction n with
  | zero => exact Or.inl Nat.cast_zero
  | succ n ih =>
    rw [Nat.cast_succ]
    exact ν.lower_add ih (Or.inr ν.unitOrder.ge)

/-- The hypothesis on q in three_units holds for the actual signed quartic
when the neighbouring rational integers are both units at 3. -/
theorem three_units_fibre {a b : ℕ} {x : K} (hv : ν.v 3 = 1)
    (ha : ¬3 ∣ a) (hb : ¬3 ∣ b) (hs : a+1=b ∨ b+1=a)
    (hf : Cover.Fibre (a:K) (b:K) x) : ν.Holds x (3/4) := by
  have hs' : ((a:K)-b)^2 = 1 := by
    rcases hs with hs | hs
    · rw [← hs, Nat.cast_succ]; ring
    · rw [← hs, Nat.cast_succ]; ring
  have hd : 3 ∣ a+b := ⟨a/3 + b/3 + 1, by omega⟩
  have hf' := (Cover.quartic_iff (x:=x) hs').mpr hf
  unfold Cover.quartic at hf'
  refine ν.three_units hv ?_ hf'
  have hsg : (a:K)-b ≠ 0 := by intro h; rw [h] at hs'; norm_num at hs'
  have h0 : ν.v ((a:K)-b) = 0 := by
    have h := ν.power hsg 2
    rw [hs', ν.unitOrder] at h
    norm_num at h
    linarith
  obtain ⟨k,hk⟩ := hd
  have eq : (8:K)*(a+b) = 3*((8*k:ℕ):K) := by
    rw [← Nat.cast_add, hk]
    push_cast
    ring
  rw [eq]
  by_cases hz : ((8*k:ℕ):K) = 0
  · exact Or.inl (by rw [hz, mul_zero, mul_zero])
  have hp := (ν.nat_integral (8*k)).resolve_left hz
  apply Or.inr
  rw [ν.mul hsg (mul_ne_zero (by norm_num) hz),ν.mul (by norm_num) hz, h0, hv]
  linarith

end LocalOrder
end Twelve
