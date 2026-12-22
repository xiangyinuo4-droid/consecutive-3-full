import Twelve.Jets

/-!
The nonunit sector at 3. Derive the logarithmic congruence from equality
of multiplicative lifts. No additive choice of lifts is assumed.
-/
namespace Twelve.Jet
variable {K J : Type*} [Field K] [CommRing J] {ν : LocalOrder K} (A : Jet ν J)

def lb (x z : K) := A.bracket x (x*z)

theorem lb_mul (x z t w : K) :
    A.lb x z * A.lb t w = A.lb (x*t) (z+w) := by
  unfold lb
  rw [A.mul]
  congr 1
  ring

theorem lb_cube (x z : K) : A.lb x z ^ 3 = A.lb (x^3) (3*z) := by
  rw [pow_succ, pow_two,A.lb_mul,A.lb_mul]
  congr 1 <;> ring

theorem lb_eq {x u y v : K} (hx : x ≠ 0) (he : A.lb x u = A.lb y v) : u = v := by
  have eq := congrArg A.proj he
  simp only [lb,A.project] at eq
  subst y
  unfold lb bracket at he
  exact mul_left_cancel₀ hx (A.inj (sub_right_inj.mp he))

theorem linear_integral {y dy : K} (hy : A.bracket y dy ∈ A.I) (a b : ℕ) :
    A.bracket (a*y-b) (a*dy) ∈ A.I := by
  have h1 : A.bracket (a:K) 0 ∈ A.I := by
    simpa [bracket] using natCast_mem A.I a
  have h2 : A.bracket (-(b:K)) 0 ∈ A.I := by
    simpa [bracket] using A.I.neg_mem (natCast_mem A.I b)
  have h := A.I.add_mem (A.I.mul_mem h1 hy) h2
  rw [A.mul, A.add] at h
  simpa only [sub_eq_add_neg, zero_mul, zero_add, add_zero, mul_comm dy] using h

theorem unit_error {x t z : K} (hx : ν.Holds x 0) (hz : A.lb x z ∈ A.I)
    (ht : A.bracket x t ∈ A.I) : ν.Deep (z - t/x) 0 := by
  have h := A.difference hz ht
  rw [show x*z - t = x * (z-t/x) by field_simp [hx.1]; ring] at h
  simpa using ν.cancel_error hx h

theorem deep_neg {x : K} {s : ℝ} (h : ν.Deep x s) : ν.Deep (-x) s := by
  simp only [LocalOrder.Deep,neg_eq_zero,ν.neg]
  exact h

theorem deep_three {x : K} {s : ℝ} (h : ν.Deep x s) : ν.Deep (3*x) s := by
  rw [show 3*x = x+x+x by ring]
  exact ν.lower_add (ν.lower_add h h) h

variable [CharZero K]

/-- The lift of the rational quotient has logarithmic depth at least −1.
The three other units need only integral brackets and multiplicative
compatibility with the chosen lifts of the quotient and y. -/
theorem three_from_jet {q u y z f g h : K}
    (hv : ν.v 3 = 1) (hy : y ≠ 0) (hy1 : 1 ≤ ν.v y)
    (hq : q ≠ 0) (hu : ν.Deep u (-1))
    (iy : A.lb y z ∈ A.I) (i4 : A.lb (3*y-4) f ∈ A.I)
    (i2 : A.lb (3*y-2) g ∈ A.I) (i1 : A.lb (y-2) h ∈ A.I)
    (he : A.lb q u * A.lb (3*y-2) g * A.lb (y-2) h ^ 3 =
      A.lb (3*y-4) f * A.lb y z ^ 3) :
    ν.Deep z (-2) := by
  have h2 := ν.order2_at_three hv
  have h4 : ν.v 4 = 0 := by rw [ν.order4,h2]; norm_num
  have h3y := mul_ne_zero (by norm_num : (3:K) ≠ 0) hy
  have hy' := ν.mul (by norm_num : (3:K) ≠ 0) hy
  have h34 := ν.sub_large h3y (by norm_num : (4:K) ≠ 0) (by linarith)
  have h32 := ν.sub_large h3y (by norm_num : (2:K) ≠ 0) (by linarith)
  have hy2 := ν.sub_large hy (by norm_num : (2:K) ≠ 0) (by linarith)
  rw [h4] at h34
  rw [h2] at h32 hy2
  rw [A.lb_cube,A.lb_cube,A.lb_mul,A.lb_mul,A.lb_mul] at he
  have eq := A.lb_eq (mul_ne_zero (mul_ne_zero hq h32.1) (pow_ne_zero 3 hy2.1)) he
  have e4 := A.linear_integral iy 3 4
  have e2 := A.linear_integral iy 3 2
  have e1 := A.linear_integral iy 1 2
  norm_num at e4 e2 e1
  have ef := A.unit_error h34 i4 e4
  have eg := A.unit_error h32 i2 e2
  have eh := A.unit_error hy2 i1 e1
  have ee := ν.lower_add (ν.lower_add ef (deep_neg eg)) (deep_neg (deep_three eh))
  refine ν.three_bound hv hy hy1 hu ?_
  rw [show u = f + 3*z-g-3*h by linear_combination eq]
  convert ee using 1
  simp only [div_eq_mul_inv]
  ring

end Twelve.Jet
