import Twelve.Principle

/-! Work with a single representative of the logarithmic coefficient
of each nonzero x, chosen modulo integral elements. No multiplicative
section of this quotient is required. -/
namespace Twelve.Paper
noncomputable section
variable {K J : Type} [Field K] [CharZero K] [CommRing J]
  {p : ℕ} {ν : LocalOrder K}

structure Coefficients (p : ℕ) (ν : LocalOrder K) (J : Type) [CommRing J] where
  A : Jet ν J
  vp : ∀ n : ℕ, 0 < n → ν.Holds n (n.factorization p)
  L : K → K
  integral : ∀ {x}, x ≠ 0 → ν.Deep x 0 → A.lb x (L x) ∈ A.I
  small : ∀ {t}, ν.Deep t 0 → A.e t ∈ A.I
  rat : ∀ {x}, RatElt x → ν.Deep x 0 → A.lift x ∈ A.I
  ratlog : ∀ {x}, RatElt x → x ≠ 0 → ν.Deep (L x) (if ν.v x = 0 then 0 else -1)
  four : ν.Deep (L 4) 0
  mul : ∀ {x y}, x ≠ 0 → y ≠ 0 → ν.Deep (L (x*y) - (L x + L y)) 0

namespace Coefficients
variable (C : Coefficients p ν J)

def Valid (x l : K) : Prop := x ≠ 0 ∧ ν.Deep (C.L x - l) 0

omit [CharZero K] in
theorem exact_rep {x : K} (hx : x ≠ 0) : C.Valid x (C.L x) :=
  ⟨hx,Or.inl (sub_self _)⟩

omit [CharZero K] in
theorem valid_mul {x y l k : K} (a : C.Valid x l) (b : C.Valid y k) :
    C.Valid (x*y) (l+k) := by
  refine ⟨mul_ne_zero a.1 b.1, ?_⟩
  convert ν.lower_add (C.mul a.1 b.1) (ν.lower_add a.2 b.2) using 1
  ring

omit [CharZero K] in
theorem solve_factor {x y l k : K} (a : C.Valid (x*y) l) (b : C.Valid y k) :
    C.Valid x (l-k) := by
  have hx := left_ne_zero_of_mul a.1
  refine ⟨hx, ?_⟩
  convert ν.lower_add a.2 (Jet.deep_neg (ν.lower_add (C.mul hx b.1) b.2)) using 1
  ring

omit [CharZero K] in
theorem valid_cube {x l : K} (a : C.Valid x l) : C.Valid (x^3) (3*l) := by
  convert C.valid_mul (C.valid_mul a a) a using 1 <;> ring

omit [CharZero K] in
theorem integral_rep {x l : K} (a : C.Valid x l) (h : ν.Deep x 0) :
    C.A.lb x l ∈ C.A.I := by
  have small := C.small (ν.deepen (ν.deep_mul h a.2) (by norm_num))
  have t := C.A.I.add_mem (C.integral a.1 h) small
  rw [show C.A.lb x l = C.A.lb x (C.L x) + C.A.e (x * (C.L x-l)) by
    unfold Jet.lb Jet.bracket
    rw [mul_sub,map_sub]
    ring]
  exact t

theorem valid_four {x l d} (h : C.Valid x l) (hl : ν.Deep l d) :
    (∃ z, C.Valid (4*x) z ∧ ν.Deep z d) ∧ (∃ z, C.Valid (4/x) z ∧ ν.Deep z d) := by
  have h4 : C.Valid 4 0 := ⟨by norm_num,by simpa using C.four⟩
  have h4' : C.Valid (4/x*x) 0 := by rwa [div_mul_cancel₀ _ h.1]
  exact ⟨⟨l, by simpa only [zero_add] using C.valid_mul h4 h,hl⟩,
    ⟨-l, by simpa only [zero_sub] using C.solve_factor h4' h, Jet.deep_neg hl⟩⟩

omit [CharZero K] in
theorem quotient_last {q h k f g lh lk lf lg : K} (rq : RatElt q) (nq : q ≠ 0)
    (vh : C.Valid h lh) (vk : C.Valid k lk) (vf : C.Valid f lf)
    (vg : C.Valid g lg) (eq : q*h*k^3 = f*g^3) :
    ∃ lq, ν.Deep lq (if ν.v q = 0 then 0 else -1) ∧
        C.A.lb q lq * C.A.lb h lh * C.A.lb k lk ^ 3 = C.A.lb f lf * C.A.lb g lg ^ 3 := by
  have vf' := C.valid_mul vf (C.valid_cube vg)
  rw [← eq] at vf'
  have v := C.solve_factor (C.solve_factor vf' (C.valid_cube vk)) vh
  refine ⟨lf+3*lg-3*lk-lh,ν.adjust_error (C.ratlog rq nq) v.2 (by split <;> norm_num),?_⟩
  rw [C.A.lb_cube,C.A.lb_cube,C.A.lb_mul,C.A.lb_mul,C.A.lb_mul,eq]
  congr 1
  ring

def rules : Rules p ν J where
  A := C.A
  valid := C.Valid
  one := by
    have z := C.solve_factor (x:=1) (y:=1) (l:=C.L 1) (by simpa using C.exact_rep one_ne_zero)
      (C.exact_rep one_ne_zero)
    simpa using z
  vp := C.vp
  v2 := by
    have h := (C.vp 2 (by decide)).2
    rw [Nat.Prime.factorization (by decide : Nat.Prime 2),Finsupp.single_apply] at h
    push_cast at h
    simpa [eq_comm] using h
  v3 := by
    have h := (C.vp 3 (by decide)).2
    rw [Nat.Prime.factorization (by decide : Nat.Prime 3),Finsupp.single_apply] at h
    push_cast at h
    simpa [eq_comm] using h
  choose := fun hx => ⟨_,C.exact_rep hx⟩
  integral := C.integral_rep
  rat := C.rat
  four := fun hx hl _ => C.valid_four hx hl
  compatible := C.quotient_last

end Coefficients
end
end Twelve.Paper
