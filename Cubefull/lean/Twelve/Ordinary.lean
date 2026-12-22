import Twelve.Reciprocal

/-!
At all odd residue characteristics the signed fibre determines the
multiplicity of the simple sector. The argument uses the sum of the four
roots and the divided difference of the signed numerator equation.
-/
namespace Twelve.LocalOrder
variable {K : Type*} [Field K] [CharZero K] (ν : LocalOrder K)

theorem signed_coefficient {a b : K} {m : ℝ} (h2 : ν.v 2 = 0)
    (ha : ν.Holds a m) (hs : (a-b)^2 = 1) : ν.Holds (16*((a-b)*a)) m := by
  have ns : a-b ≠ 0 := by intro h; simp [h] at hs
  have hsg : ν.v (a-b) = 0 := by
    have hv := ν.power ns 2
    rw [hs, ν.unitOrder] at hv
    norm_num at hv
    linarith
  have h16 : ν.v 16 = 0 := by
    rw [show (16:K) = 2^4 by norm_num, ν.power (by norm_num), h2, mul_zero]
  exact ⟨mul_ne_zero (by norm_num) (mul_ne_zero ns ha.1), by
    rw [ν.mul (by norm_num) (mul_ne_zero ns ha.1), ν.mul ns ha.1, ha.2, hsg,h16]
    ring⟩

theorem odd_split {a b x : K} {m : ℝ}
    (h2 : ν.v 2 = 0) (ha : ν.Holds a m) (hm : 0 < m) (hb : b ≠ 0)
    (hs : (a-b)^2 = 1) (hf : Cover.Fibre a b x) :
    (ν.Holds x 0 ∧ ν.Holds (x-1) m ∧ ν.Holds (x+3) 0) ∨
    (ν.Holds (x-1) 0 ∧ m/3 ≤ ν.v (x+3) ∧ ν.v (x+3) = m/3 + ν.v x) := by
  obtain ⟨nx,n1,_,_,n3⟩ := Cover.avoid ha.1 hb hs hf
  have ne1 := sub_ne_zero.mpr n1
  have ne3 : x+3 ≠ 0 := by rwa [← sub_neg_eq_add, sub_ne_zero]
  have h4 : ν.Holds 4 0 := ⟨by norm_num,by rw [ν.order4,h2,mul_zero]⟩
  have hc := ν.signed_coefficient h2 ha hs
  have eq := congrArg ν.v (Cover.signed_num hs hf)
  unfold Cover.num at eq
  rw [ν.mul ne1 (pow_ne_zero _ ne3),ν.power ne3,
    ν.mul hc.1 (pow_ne_zero _ nx),ν.power nx,hc.2] at eq
  norm_num at eq
  have hn : 0 ≤ ν.v x := by
    apply le_of_not_gt
    intro h
    have p := (ν.add_small nx (neg_ne_zero.mpr one_ne_zero)
      (by rw [ν.neg,ν.unitOrder]; exact h)).2
    rw [← sub_eq_add_neg] at p
    have h3 : ν.Deep 3 0 := by simpa using ν.nat_integral 3
    have q := (ν.preserve (show ν.Holds x (ν.v x) from ⟨nx,rfl⟩) h3 h).2
    linarith
  by_cases h : 0 < ν.v (x-1)
  · have hx := ν.preserve (show ν.Holds 1 0 from ⟨one_ne_zero,ν.unitOrder⟩)
      (show ν.Deep (x-1) (ν.v (x-1)) from Or.inr le_rfl) h
    have hy := ν.preserve h4 (show ν.Deep (x-1) (ν.v (x-1)) from Or.inr le_rfl) h
    rw [show (1:K)+(x-1) = x by ring] at hx
    rw [show (4:K)+(x-1) = x+3 by ring] at hy
    exact Or.inl ⟨hx,⟨ne1,by linarith [hx.2,hy.2]⟩,hy⟩
  · have hp : 0 < ν.v (x+3) := by linarith
    have hy := ν.sub_large ne3 h4.1 (by rw [h4.2]; exact hp)
    rw [show x+3-4=x-1 by ring,h4.2] at hy
    exact Or.inr ⟨hy,by linarith [hy.2],by linarith [hy.2]⟩

/-- Work on the side having positive order. For the other orientation
use the flip of the fibre with -x and the same hypotheses on 2,3. -/
theorem ordinary {a b x : K} {m : ℝ}
    (h2 : ν.v 2 = 0) (h3 : ν.v 3 = 0) (ha : ν.Holds a m) (hm : 0 < m)
    (hb : b ≠ 0) (hs : (a-b)^2 = 1) (hf : Cover.Fibre a b x) :
    ν.Holds x 0 ∧ ((ν.Holds (x-1) m ∧ ν.Holds (x+3) 0) ∨
                     (ν.Holds (x-1) 0 ∧ ν.Holds (x+3) (m/3))) := by
  rcases ν.odd_split h2 ha hm hb hs hf with ⟨hx,h1,h3⟩|⟨h1,hlo,he⟩
  · exact ⟨hx,Or.inl ⟨h1,h3⟩⟩
  have ne3 : x+3 ≠ 0 := by
    rw [← sub_neg_eq_add, sub_ne_zero]
    exact (Cover.avoid ha.1 hb hs hf).2.2.2.2
  have hx := ν.sub_large ne3 (by norm_num : (3:K) ≠ 0) (by rw [h3]; linarith)
  rw [add_sub_cancel_right,h3] at hx
  exact ⟨hx,Or.inr ⟨h1,⟨ne3,by linarith [hx.2]⟩⟩⟩

theorem three_split {a b x : K} {m : ℝ}
    (h3 : ν.v 3 = 1) (ha : ν.Holds a m) (hm : 3 ≤ m)
    (hb : ν.Holds b 0) (hs : (a-b)^2 = 1) (hf : Cover.Fibre a b x) :
    (ν.Holds x 0 ∧ ν.Holds (x-1) m) ∨ (ν.Holds x 1 ∧ ν.Holds (x-1) 0) := by
  rcases ν.odd_split (ν.order2_at_three h3) ha (by linarith) hb.1 hs hf
    with ⟨hx,h1,_⟩|⟨h1,hlo,_⟩
  · exact Or.inl ⟨hx,h1⟩
  have hp := ν.lower_add (show ν.Deep (x+3) 1 from Or.inr (by linarith))
    (show ν.Deep (-3) 1 from Or.inr (by rw [ν.neg,h3]))
  rw [show x+3+ -3=x by ring] at hp
  have h := hp.resolve_left (Cover.avoid ha.1 hb.1 hs hf).1
  exact Or.inr ⟨(ν.three_nonunit h3 ha hm hb hs hf (by linarith)).2.2.2.1,h1⟩

omit [CharZero K] in
private theorem secant_integral {x y : K}
    (hx : ν.Holds x 0) (hy : ν.Holds y 0) :
    ν.Deep (x^2+x*y+y^2) 0 := by
  have xx : ν.Deep (x^2) 0 := by simpa using ν.lo (ν.holds_pow hx 2)
  have xy : ν.Deep (x*y) 0 := by simpa using ν.lo (ν.holds_mul hx hy)
  have yy : ν.Deep (y^2) 0 := by simpa using ν.lo (ν.holds_pow hy 2)
  exact ν.lower_add (ν.lower_add xx xy) yy

theorem simple_unique {a b x y : K} {m : ℝ}
    (h2 : ν.v 2 = 0) (ha : ν.Holds a m) (hm : 0 < m) (hb : b ≠ 0)
    (hs : (a-b)^2 = 1) (fx : Cover.Fibre a b x) (fy : Cover.Fibre a b y)
    (hx : ν.Holds (x-1) m) (hy : ν.Holds (y-1) m) : x = y := by
  obtain ⟨xu,_,x3⟩ := (ν.odd_split h2 ha hm hb hs fx).resolve_right
    (fun h => (ne_of_gt hm) (hx.2.symm.trans h.1.2))
  obtain ⟨yu,_,y3⟩ := (ν.odd_split h2 ha hm hb hs fy).resolve_right
    (fun h => (ne_of_gt hm) (hy.2.symm.trans h.1.2))
  let C := 16*((a-b)*a)
  have hc : ν.Holds C m := ν.signed_coefficient h2 ha hs
  have hl : ν.Holds ((x+3)^3) 0 := by simpa using ν.holds_pow x3 3
  have hp := ν.deep_mul (ν.lo hy) (ν.secant_integral x3 y3)
  have hq := ν.deep_mul (ν.lo hc) (ν.secant_integral xu yu)
  simp only [add_zero] at hp hq
  have h := ν.preserve (ν.preserve hl hp hm) (Jet.deep_neg hq) hm
  let L := (x+3)^3 + (y-1)*((x+3)^2+(x+3)*(y+3)+(y+3)^2) + -(C*(x^2+x*y+y^2))
  have ex := Cover.signed_num hs fx
  have ey := Cover.signed_num hs fy
  unfold Cover.num at ex ey
  have hz : (x-y)*L = 0 := by
    unfold L C
    linear_combination ex - ey
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right h.1)

/-- Exactly one root in any four-root enumeration lies in the simple
sector. The sum alone rules out four roots close to -3 even at p = 3. -/
theorem oriented_unique {a b : K} {m : ℝ} {x : Fin 4 → K}
    (h2 : ν.v 2 = 0) (ha : ν.Holds a m) (hm : 0 < m) (hb : b ≠ 0)
    (hs : (a-b)^2 = 1) (hf : ∀ i, Cover.Fibre a b (x i))
    (sum : ∑ i, x i = (a-b)*(8*(a+b))) (inj : Function.Injective x) :
    ∃! i, ν.Holds (x i - 1) m := by
  have ex : ∃ i, ν.Holds (x i - 1) m := by
    by_contra ht
    have big (i) : ν.Deep (x i + 3) (m/3) := by
      rcases ν.odd_split h2 ha hm hb hs (hf i) with h|h
      · exact (ht ⟨i,h.2.1⟩).elim
      · exact Or.inr h.2.1
    have hv := ν.lower_add (ν.lower_add (big 0) (big 1)) (ν.lower_add (big 2) (big 3))
    have hc := ν.lo (ν.signed_coefficient h2 ha hs)
    have h4 : ν.Holds 4 0 := ⟨by norm_num,by rw [ν.order4,h2,mul_zero]⟩
    have hh := ν.preserve h4 hc hm
    have id : (x 0+3+(x 1+3))+(x 2+3+(x 3+3)) = 4 + 16*((a-b)*a) := by
      simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty] at sum
      change x 0 + (x 1 + (x 2 + (x 3 + 0))) = _ at sum
      linear_combination sum - 8*hs
    rw [id] at hv
    have := hv.resolve_left hh.1
    linarith [hh.2]
  obtain ⟨i,hi⟩ := ex
  exact ⟨i,hi,fun j hj => inj (ν.simple_unique h2 ha hm hb hs (hf j) (hf i) hj hi)⟩

private theorem ordinary_factor {a b x : K}
    (h2 : ν.v 2 = 0) (h3 : ν.v 3 = 0) (ha : ν.Holds a 0) (hb : b ≠ 0)
    (hs : (a-b)^2 = 1) (hf : Cover.Fibre a b x) :
    ν.Holds x 0 ∧ ν.Holds (x+3) 0 := by
  obtain ⟨nx,n1,_,_,n3⟩ := Cover.avoid ha.1 hb hs hf
  have ne1 := sub_ne_zero.mpr n1
  have ne3 : x+3 ≠ 0 := by rwa [← sub_neg_eq_add, sub_ne_zero]
  have hc := ν.signed_coefficient h2 ha hs
  have eq := congrArg ν.v (Cover.signed_num hs hf)
  unfold Cover.num at eq
  rw [ν.mul ne1 (pow_ne_zero _ ne3),ν.power ne3,
    ν.mul hc.1 (pow_ne_zero _ nx),ν.power nx,hc.2] at eq
  norm_num at eq
  have n1' := neg_ne_zero.mpr (one_ne_zero : (1:K) ≠ 0)
  have hn3 : (3:K) ≠ 0 := by norm_num
  have han : ν.v (-1) = 0 := by rw [ν.neg,ν.unitOrder]
  have vx : ν.v x = 0 := by
    rcases lt_trichotomy (ν.v x) 0 with h|h|h
    · have p := (ν.add_small nx n1' (by rwa [han])).2
      rw [← sub_eq_add_neg] at p
      have q := (ν.add_small nx hn3 (by rwa [h3])).2
      linarith
    · exact h
    · have p := (ν.sub_large nx one_ne_zero (by rwa [ν.unitOrder])).2
      have q := (ν.add_small hn3 nx (by rwa [h3])).2
      rw [ν.unitOrder] at p
      rw [add_comm,h3] at q
      linarith
  have h1' := ν.add nx n1' (by rwa [← sub_eq_add_neg])
  have h3' := ν.add nx hn3 ne3
  rw [← sub_eq_add_neg,vx,han,min_self] at h1'
  rw [vx,h3,min_self] at h3'
  exact ⟨⟨nx,vx⟩,⟨ne3,by linarith⟩⟩

omit [CharZero K] in
private theorem slope_of_units {a b x : K}
    (hs : (a-b)^2 = 1) (hf : Cover.Fibre a b x)
    (hx : ν.Holds x 0) (hp : ν.Holds (x+3) 0) (hn : ν.Holds (x-3) 0) :
    ν.Holds (Cover.slope a b x) 0 := by
  have h := Cover.slope_identity a b x
  rw [(Cover.quartic_iff hs).mpr hf,mul_zero,sub_zero,
    show x^2-9 = (x+3)*(x-3) by ring] at h
  have hu := ν.holds_pow (ν.holds_mul hp hn) 2
  rw [← h,add_zero,mul_zero] at hu
  have ne := right_ne_zero_of_mul hu.1
  exact ⟨ne,by simpa only [ν.mul hx.1 ne,hx.2,zero_add] using hu.2⟩

/-- If both inputs are units at p away from 2 and 3, no root loses
precision in the derivative of the quartic. -/
theorem ordinary_unit {a b x : K}
    (h2 : ν.v 2 = 0) (h3 : ν.v 3 = 0) (ha : ν.Holds a 0) (hb : ν.Holds b 0)
    (hs : (a-b)^2 = 1) (hf : Cover.Fibre a b x) :
    ν.Holds x 0 ∧ ν.Holds (Cover.slope a b x) 0 := by
  obtain ⟨hx,hp⟩ := ν.ordinary_factor h2 h3 ha hb.1 hs hf
  have hs' : (b-a)^2 = 1 := by rw [← neg_sub,neg_sq,hs]
  have hn := (ν.ordinary_factor h2 h3 hb ha.1 hs' (Cover.flip hf)).2
  rw [show -x+3 = -(x-3) by ring] at hn
  exact ⟨hx, ν.slope_of_units hs hf hx hp
    ⟨neg_ne_zero.mp hn.1,by rw [← ν.neg]; exact hn.2⟩⟩

omit [CharZero K] in
/-- At 3 every unit root of the signed quartic has unit derivative. -/
theorem three_simple {a b x : K}
    (hv : ν.v 3 = 1) (hs : (a-b)^2 = 1) (hf : Cover.Fibre a b x)
    (hx : ν.Holds x 0) : ν.Holds (Cover.slope a b x) 0 := by
  have h3 : ν.Deep 3 1 := Or.inr hv.ge
  apply ν.slope_of_units hs hf hx (ν.preserve hx h3 (by norm_num))
  rw [sub_eq_add_neg]
  exact ν.preserve hx (Jet.deep_neg h3) (by norm_num)

end Twelve.LocalOrder
