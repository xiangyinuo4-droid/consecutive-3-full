import Twelve.Ordinary

/-!
Even numerator of order m ≥ 4.  We work directly with the signed identity
(x-1)(x+3)³=16(a-b)a x³. For m>4 we recover the multiplicity of the
exceptional branch by taking the product over the quartic fibre.
-/
namespace Twelve
namespace LocalOrder
variable {K : Type*} [Field K] [CharZero K] (ν : LocalOrder K)

theorem two_depths {a b x : K} {m : ℝ} (hv : ν.v 2 = 1)
    (ha : ν.Holds a m) (hm : 4 ≤ m) (hb : ν.Holds b 0)
    (hs : (a-b)^2 = 1) (hf : Cover.Fibre a b x) :
    ν.Holds x 0 ∧
    ((ν.Holds (x-1) (m-2) ∧ ν.Holds (x+3) 2) ∨
    (4 < m ∧ ν.Holds (x-1) 2 ∧ ν.Holds (x+3) (2+(m-4)/3))) := by
  obtain ⟨hx,hxm,_,_,hxp⟩ := Cover.avoid ha.1 hb.1 hs hf
  have hy := sub_ne_zero.mpr hxm
  have hz : x+3 ≠ 0 := by rwa [← sub_neg_eq_add,sub_ne_zero]
  have h4 : ν.v 4 = 2 := by rw [ν.order4,hv];norm_num
  have h16 : ν.v 16 = 4 := by
    rw [show (16:K)=4^2 by norm_num, ν.power (by norm_num),h4]; norm_num
  have h3 : ν.v 3 = 0 := by
    have he := (ν.add_small (a:=1) (b:=2) one_ne_zero (by norm_num)
      (by rw [ν.unitOrder,hv]; norm_num)).2
    rw [ν.unitOrder] at he
    norm_num at he
    exact he
  have hab := ν.sub_large ha.1 hb.1 (by rw [ha.2,hb.2];linarith)
  have ev := congrArg ν.v (Cover.signed_num hs hf)
  unfold Cover.num at ev
  rw [ν.mul hy (pow_ne_zero _ hz),ν.power hz,ν.mul
    (mul_ne_zero (by norm_num) (mul_ne_zero hab.1 ha.1)) (pow_ne_zero _ hx),ν.power hx,
    ν.mul (by norm_num) (mul_ne_zero hab.1 ha.1),ν.mul hab.1 ha.1,
    hab.2,hb.2,ha.2,h16] at ev
  norm_num at ev
  have h0 : ν.v x = 0 := by
    rcases lt_trichotomy (ν.v x) 0 with lt|eq|gt
    · have hh := (ν.add_small hx (neg_ne_zero.mpr one_ne_zero)
        (by rwa [ν.neg,ν.unitOrder])).2
      rw [← sub_eq_add_neg] at hh
      have hh' := (ν.add_small hx (b:=3) (by norm_num) (by rwa [h3])).2
      linarith
    · exact eq
    · have hh := (ν.sub_large hx one_ne_zero (by rwa [ν.unitOrder])).2
      rw [ν.unitOrder] at hh
      have hh' := (ν.add_small (a:=3) (by norm_num) hx (by rwa [h3])).2
      rw [h3,add_comm] at hh'
      linarith
  refine ⟨⟨hx,h0⟩,?_⟩
  rcases lt_trichotomy (ν.v (x-1)) (ν.v (x+3)) with lt|eq|gt
  · have h := (ν.sub_large hz hy lt).2
    rw [show x+3-(x-1)=4 by ring,h4] at h
    exact Or.inr ⟨by linarith, ⟨hy,h.symm⟩, hz,by linarith⟩
  · have h := ν.add hz (neg_ne_zero.mpr hy)
      (show x+3 + -(x-1) ≠ 0 by rw [show x+3 + -(x-1)=4 by ring]; norm_num)
    rw [show x+3 + -(x-1)=4 by ring, h4,ν.neg,eq,min_self] at h
    exact Or.inl ⟨⟨hy,by linarith⟩,hz,by linarith⟩
  · have h := (ν.sub_large hy hz gt).2
    rw [show x-1-(x+3) = -4 by ring,ν.neg,h4] at h
    exact Or.inl ⟨⟨hy,by linarith⟩,hz,h.symm⟩

theorem two_high {a b x : K} {m : ℝ} (hv : ν.v 2 = 1)
    (ha : ν.Holds a m) (hm : 4 ≤ m) (hb : ν.Holds b 0)
    (hs : (a-b)^2 = 1) (hf : Cover.Fibre a b x) :
    let y := (x-1)/4
    (ν.Holds y (m-4) ∧ ν.Holds (y+1) 0 ∧ ν.Holds (x-1) (m-2)) ∨
    (4 < m ∧ ν.Holds y 0 ∧ ν.Holds (y+1) ((m-4)/3) ∧ ν.Holds (x-1) 2) := by
  dsimp only
  rw [show (x-1)/4+1=(x+3)/4 by ring]
  have h4 : ν.Holds 4 2 := ⟨by norm_num, by rw [ν.order4,hv];norm_num⟩
  have div4 {u : K} {d : ℝ} (h : ν.Holds u d) : ν.Holds (u/4) (d-2) :=
    ⟨div_ne_zero h.1 h4.1, by rw [ν.quotient h.1 h4.1,h.2,h4.2]⟩
  rcases (ν.two_depths hv ha hm hb hs hf).2 with ⟨hy,hz⟩|⟨ht,hy,hz⟩
  · exact Or.inl ⟨by convert div4 hy using 1; ring,by simpa using div4 hz,hy⟩
  · exact Or.inr ⟨ht,by simpa using div4 hy,by convert div4 hz using 1; ring,hy⟩

end LocalOrder
end Twelve

namespace Twelve.Cover
variable {K : Type*} [Field K]

/-- Successive division by distinct known roots, evaluated at any t.
No additional splitting or valuation assumptions. -/
theorem quartic_product {a b : K} {x : Fin 4 → K} (hs : (a-b)^2 = 1)
    (hi : Function.Injective x) (hf : ∀ i, Fibre a b (x i)) (t : K) :
    ∏ i, (x i - t) = quartic a b t := by
  let B := x 0 - (a-b)*(8*(a+b))
  let C := 18+x 0*B
  let F (u : K) := u^3+B*u^2+C*u+x 0*C
  have fac1 (u : K) : quartic a b u = (u-x 0)*F u := by
    have h := (quartic_iff hs).mpr (hf 0)
    unfold F C B
    unfold quartic at *
    linear_combination h
  have z1 (i : Fin 4) (h : i ≠ 0) : F (x i) = 0 := by
    have hz := (quartic_iff hs).mpr (hf i)
    rw [fac1] at hz
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (hi.ne h))
  let D := B + x 1
  let G (u : K) := u^2+D*u+C+x 1*D
  have fac2 (u : K) : F u = (u-x 1)*G u := by
    have h := z1 1 (by decide)
    unfold F at *
    unfold G D
    linear_combination h
  have z2 (i : Fin 4) (h : i ≠ 0) (h' : i ≠ 1) : G (x i) = 0 := by
    have hz := z1 i h
    rw [fac2] at hz
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (hi.ne h'))
  have fac3 (u : K) : G u = (u-x 2)*(u+D+x 2) := by
    have h := z2 2 (by decide) (by decide)
    unfold G at *
    linear_combination h
  have hz := z2 3 (by decide) (by decide)
  rw [fac3] at hz
  have hz' := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (hi.ne (by decide : (3:Fin 4) ≠ 2)))
  have he : t+D+x 2=t-x 3 := by linear_combination hz'
  rw [fac1,fac2,fac3,he]
  simp [Fin.prod_univ_succ]
  ring

theorem quartic_product_one {a b : K} {x : Fin 4 → K} (hs : (a-b)^2 = 1)
    (hi : Function.Injective x) (hf : ∀ i, Fibre a b (x i)) :
    ∏ i, (x i - 1) = -16*((a-b)*a) := by
  rw [quartic_product hs hi hf]
  unfold quartic
  linear_combination 8*hs

end Twelve.Cover

namespace Twelve.LocalOrder
variable {K : Type*} [Field K] [CharZero K] (ν : LocalOrder K)

omit [CharZero K] in
theorem sum_four {x : Fin 4 → K} (hx : ∀ i, x i ≠ 0) :
    ∑ i, ν.v (x i) = ν.v (∏ i, x i) := by
  simp [Fin.prod_univ_succ,Fin.sum_univ_succ]
  rw [ν.mul (hx 0) (mul_ne_zero (hx 1) (mul_ne_zero (hx 2) (hx 3))),
      ν.mul (hx 1) (mul_ne_zero (hx 2) (hx 3)), ν.mul (hx 2) (hx 3)]

theorem two_high_index {a b : K} {x : Fin 4 → K} {m : ℝ} (hv : ν.v 2 = 1)
    (ha : ν.Holds a m) (hm : 4 < m) (hb : ν.Holds b 0)
    (hs : (a-b)^2 = 1) (hf : ∀ i, Cover.Fibre a b (x i))
    (hi : Function.Injective x) :
    ∃ j : Fin 4, (∀ i, ν.Holds (x i - 1) (if i = j then m-2 else 2)) ∧
      (∀ i, ν.Holds (x i + 3) (if i = j then 2 else 2+(m-4)/3)) := by
  have hprod := Cover.quartic_product_one hs hi hf
  have ht (i : Fin 4) := (ν.two_depths hv ha hm.le hb hs (hf i)).2
  have hne (i : Fin 4) : x i - 1 ≠ 0 := sub_ne_zero.mpr (Cover.avoid ha.1 hb.1 hs (hf i)).2.1
  have h16 : ν.v 16 = 4 := by
    rw [show (16:K)=4^2 by norm_num, ν.power (by norm_num),ν.order4,hv];norm_num
  have hab := ν.sub_large ha.1 hb.1 (by rw [ha.2,hb.2];linarith)
  have hsum := ν.sum_four hne
  rw [hprod,ν.mul (by norm_num) (mul_ne_zero hab.1 ha.1), ν.neg,h16,ν.mul hab.1 ha.1,
    hab.2,hb.2,ha.2] at hsum
  have hex : ∃ i, ν.v (x i-1) ≠ 2 := by
    by_contra! h
    simp [h] at hsum
    linarith
  obtain ⟨j,hj⟩ := hex
  have hs' := (ht j).resolve_right (fun h => hj h.2.1.2)
  have hle (i : Fin 4) (_ : i ∈ Finset.univ) :
      (if i = j then m-2 else 2) ≤ ν.v (x i-1) := by
    by_cases hij : i = j
    · subst i; simp [hs'.1.2]
    rw [if_neg hij]
    rcases ht i with h|h
    · rw [h.1.2]; linarith
    · exact h.2.1.2.ge
  have eq : (∑ i : Fin 4, (if i = j then m-2 else 2)) = ∑ i, ν.v (x i-1) := by
    have h (i : Fin 4) : (if i=j then m-2 else 2) = (if i=j then m-4 else 0) + 2 := by
      split <;> ring
    simp only [h,Finset.sum_add_distrib]
    simp [hsum]
    ring
  have he := (Finset.sum_eq_sum_iff_of_le hle).mp eq
  refine ⟨j,fun i => ⟨hne i,(he i (Finset.mem_univ i)).symm⟩,?_⟩
  intro i
  by_cases hij : i = j
  · subst i; simpa using hs'.2
  rw [if_neg hij]
  have he' := he i (Finset.mem_univ i)
  rw [if_neg hij] at he'
  rcases ht i with h|h
  · exfalso; linarith [h.1.2]
  · exact h.2.2
end Twelve.LocalOrder

namespace Twelve.Cover
variable {K : Type*} [Field K] [CharZero K]

theorem signed_four {a b x : K} (hs : (a-b)^2 = 1) (hf : Fibre a b x) :
    let y := (x-1)/4
    y*(y+1)^3 = ((a-b)*a/16) * (4*y+1)^3 := by
  have h := signed_num hs hf
  unfold num at h
  dsimp
  linear_combination h/256

end Twelve.Cover

namespace Twelve.LocalOrder
variable {K : Type*} [Field K] (ν : LocalOrder K)

/-- For y*(y+1)^3 = q*(4*y+1)^3 write ly,lz,lq,lx for the logarithmic
coefficients of the four factors. The three congruences are the
multiplicative and polynomial rules [B, Lemma 4.1]. Clearing by x*z
before subtracting the additive errors avoids dividing them by nonunits.
The residual coefficient is (2*y-1)^2. -/
theorem four_log {y ly lz lx lq : K} {d k : ℝ}
    (hy : ν.Deep y 0) (hz : ν.Deep (y+1) d) (hd : 0 ≤ d)
    (hx : ν.Holds (4*y+1) 0) (hw : ν.Holds (2*y-1) 0)
    (hu : ν.Deep lq k)
    (em : ν.Deep (ly+3*lz-(lq+3*lx)) 0) (ea : ν.Deep ((y+1)*lz-y*ly) 0)
    (ex : ν.Deep ((4*y+1)*lx-4*(y*ly)) 0) :
    ν.Deep ly (min 0 (d+k)) := by
  have hz' := ν.lower_add hy (show ν.Deep 1 0 from Or.inr ν.unitOrder.ge)
  have hm := ν.deep_mul (ν.deep_mul (ν.lo hx) hz') em
  have ha := Jet.deep_neg (Jet.deep_three (ν.deep_mul (ν.lo hx) ea))
  have hxx := Jet.deep_three (ν.deep_mul (ν.deepen hz hd) ex)
  norm_num at hm ha hxx
  have h : ν.Deep ((2*y-1)^2*ly - (4*y+1)*(y+1)*lq) 0 := by
    convert ν.lower_add (ν.lower_add hm ha) hxx using 1
    ring
  have h' := Jet.deep_neg h
  rw [neg_sub] at h'
  have hb : ν.Deep ((4*y+1)*(y+1)*lq) (min 0 (d+k)) :=
    ν.deepen (ν.deep_mul (ν.deep_mul (ν.lo hx) hz) hu) (by rw [zero_add]; exact min_le_right _ _)
  have hv := ν.adjust_error hb h' (min_le_left _ _)
  simpa using ν.cancel_error (ν.holds_pow hw 2) hv

variable [CharZero K]

theorem four_units {y : K} (h2 : ν.v 2 = 1) (hy : ν.Deep y 0) :
    ν.Holds (4*y+1) 0 ∧ ν.Holds (2*y-1) 0 := by
  have h1 : ν.Holds 1 0 := ⟨one_ne_zero,ν.unitOrder⟩
  have h : ν.Holds 2 1 := ⟨by norm_num,h2⟩
  have h4 : ν.Holds 4 2 := ⟨by norm_num, by rw [ν.order4,h2];norm_num⟩
  constructor
  · rw [add_comm]
    exact ν.preserve h1 (ν.deep_mul (ν.lo h4) hy) (by norm_num)
  · rw [sub_eq_add_neg,add_comm]
    exact ν.preserve (show ν.Holds (-1) 0 from
      ⟨by norm_num,by rw [ν.neg,ν.unitOrder]⟩) (ν.deep_mul (ν.lo h) hy) (by norm_num)

theorem odd_four_unit {x a b : K} {m : ℝ} (h2 : ν.v 2 = 0)
    (h3 : ν.v 3 = 0) (ha : ν.Holds a m) (hm : 0 < m) (hb : b ≠ 0)
    (hs : (a-b)^2=1) (hf : Cover.Fibre a b x) :
    ν.Holds (2*((x-1)/4)-1) 0 := by
  have h6 : ν.v 6 = 0 := by
    rw [show (6:K)=2*3 by norm_num,ν.mul (by norm_num) (by norm_num),h2,h3,zero_add]
  have hu : ν.Holds (x-3) 0 := by
    rcases (ν.ordinary h2 h3 ha hm hb hs hf).2 with ⟨h,_⟩|⟨_,h⟩
    · have he := ν.sub_large h.1 (by norm_num : (2:K) ≠ 0) (by rw [h2,h.2];exact hm)
      rwa [show x-1-2=x-3 by ring,h2] at he
    · have he := ν.sub_large h.1 (by norm_num : (6:K) ≠ 0) (by rw [h6,h.2];linarith)
      rwa [show x+3-6=x-3 by ring,h6] at he
  rw [show 2*((x-1)/4)-1=(x-3)/2 by ring]
  exact ⟨div_ne_zero hu.1 (by norm_num),by rw [ν.quotient hu.1 (by norm_num),hu.2,h2,sub_zero]⟩

end Twelve.LocalOrder

namespace Twelve.Jet
variable {K J : Type*} [Field K] [CommRing J] {ν : LocalOrder K} (A : Jet ν J)

/-- Verify the three input congruences to four_log in the abstract
square-zero extension. Only multiplicative compatibility is imposed on
the brackets of the factors. No compatibility with addition is assumed. -/
theorem four_from_jet {y q ly lz lx lq : K} {d k : ℝ}
    (hy : ν.Deep y 0) (hz : ν.Deep (y+1) d) (hd : 0 ≤ d)
    (hx : ν.Holds (4*y+1) 0) (hw : ν.Holds (2*y-1) 0)
    (hq : q ≠ 0) (hu : ν.Deep lq k)
    (iy : A.lb y ly ∈ A.I) (iz : A.lb (y+1) lz ∈ A.I)
    (ix : A.lb (4*y+1) lx ∈ A.I)
    (he : A.lb q lq * A.lb (4*y+1) lx ^ 3 = A.lb y ly * A.lb (y+1) lz ^ 3) :
    ν.Deep ly (min 0 (d+k)) := by
  refine ν.four_log (ly := ly) (lz := lz) (lx := lx) hy hz hd hx hw hu ?_ ?_ ?_
  · rw [A.lb_cube,A.lb_cube,A.lb_mul,A.lb_mul] at he
    have eq := A.lb_eq (mul_ne_zero hq (pow_ne_zero 3 hx.1)) he
    exact Or.inl (sub_eq_zero.mpr eq.symm)
  · have ii : A.bracket (1:K) 0 ∈ A.I := by simpa using A.iconst 1
    simpa only [add_zero] using A.difference iz (A.iadd iy ii)
  · have ii : A.bracket (1:K) 0 ∈ A.I := by simpa using A.iconst 1
    have i4 : A.bracket (4:K) 0 ∈ A.I := by simpa using A.iconst 4
    simpa only [zero_mul,zero_add,add_zero,mul_comm (y*ly) (4:K)] using
      A.difference ix (A.iadd (A.imul i4 iy) ii)

end Twelve.Jet
