import Twelve.Coordinates
import Mathlib.Tactic.FinCases

/-! The special quartic can be solved by square and cube roots alone.
    No root-existence postulate is needed here. -/

namespace Twelve.Cover

private theorem quadratic_pair (p q : ℂ) :
    ∃ v t : ℂ, v+t = -p ∧ v*t = q := by
  let d := (p^2-4*q)^((2:ℂ)⁻¹)
  have hd : d^2 = p^2-4*q := by simp [d]
  refine ⟨(-p+d)/2,(-p-d)/2,by ring,?_⟩
  linear_combination -hd / 4

/-- Resolvent for X⁴ − W X³ + 18 X² − 27.
    We choose v+t=J, vt=−27, and (J−6)³=1728−27W². -/
theorem quadratic_factors {W : ℂ} (hw : W ≠ 0) :
    ∃ u v w t : ℂ, u+w = -W ∧ v+t+u*w=18 ∧ u*t+v*w=0 ∧ v*t= -27 := by
  let J := 6+(1728-27*W^2)^((3:ℂ)⁻¹)
  have hJ : (J-6)^3 = 1728-27*W^2 := by simp [J]
  obtain ⟨v,t,hs,hm⟩ := quadratic_pair (-J) (-27)
  rw [neg_neg] at hs
  have hd : (v-t)^2 = J^2+108 := by
    rw [← hs]
    linear_combination -4*hm
  have hr : (J-18)*(v-t)^2 + 27*W^2 = 0 := by
    rw [hd]
    linear_combination hJ
  have hne : v-t ≠ 0 := by
    intro he
    rw [he, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add] at hr
    exact (mul_ne_zero (by norm_num) (pow_ne_zero 2 hw)) hr
  refine ⟨-W*v/(v-t),v,W*t/(v-t),t,?_,?_,?_,hm⟩
  · field_simp; ring
  · have he : (-W*v/(v-t)) * (W*t/(v-t)) = 27*W^2/(v-t)^2 := by
      rw [div_mul_div_comm, ← sq]
      congr 1
      linear_combination -W^2*hm
    rw [he, hs, add_comm, ← eq_sub_iff_add_eq, div_eq_iff (pow_ne_zero 2 hne)]
    linear_combination hr
  · field_simp; ring

private theorem linear_factors {W : ℂ} (hw : W ≠ 0) :
    ∃ p q r s : ℂ, p+q+r+s = W ∧
      (∀ x : ℂ, x^4-W*x^3+18*x^2-27 = (x-p)*(x-q)*(x-r)*(x-s)) ∧
      (∀ x : ℂ, 4*x^3-3*W*x^2+36*x =
        (x-q)*(x-r)*(x-s) + (x-p)*(x-r)*(x-s) +
        (x-p)*(x-q)*(x-s) + (x-p)*(x-q)*(x-r)) := by
  obtain ⟨u,v,w,t,h₁,h₂,h₃,h₄⟩ := quadratic_factors hw
  obtain ⟨p,q,hp,hq⟩ := quadratic_pair u v
  obtain ⟨r,s,hr,hs⟩ := quadratic_pair w t
  have hL (x : ℂ) : (x-p)*(x-q) = x^2+u*x+v := by
    linear_combination hq - x*hp
  have hR (x : ℂ) : (x-r)*(x-s) = x^2+w*x+t := by
    linear_combination hs - x*hr
  refine ⟨p,q,r,s,?_,?_,?_⟩
  · linear_combination hp + hr - h₁
  · intro x
    rw [mul_assoc ((x-p)*(x-q)), hL, hR]
    linear_combination -x^3*h₁ - x^2*h₂ - x*h₃ - h₄
  · intro x
    have hx : (x-q)*(x-r)*(x-s) + (x-p)*(x-r)*(x-s) +
        (x-p)*(x-q)*(x-s) + (x-p)*(x-q)*(x-r) =
        (2*x-(p+q))*((x-r)*(x-s)) + (2*x-(r+s))*((x-p)*(x-q)) := by ring
    rw [hx, hp, hr, hR, hL]
    linear_combination -3*x^2*h₁ - 2*x*h₂ - h₃

theorem four_roots_explicit {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hs : (a-b)^2 = 1) (hw : a+b ≠ 0) :
    ∃ x : Fin 4 → ℂ, Function.Injective x ∧
      (∀ i, Fibre a b (x i)) ∧ ∑ i, x i = (a-b)*(8*(a+b)) := by
  have hsign : a-b ≠ 0 := fun h => by simp [h] at hs
  have hW := mul_ne_zero hsign (mul_ne_zero (by norm_num : (8:ℂ) ≠ 0) hw)
  obtain ⟨p,q,r,s,sm,eq,ds⟩ := linear_factors hW
  let x : Fin 4 → ℂ := ![p,q,r,s]
  have hf (i : Fin 4) : Fibre a b (x i) := by
    rw [← quartic_iff hs]
    unfold quartic
    rw [eq]
    fin_cases i <;> simp [x]
  have hslope (i : Fin 4) := slope_ne ha hb hs (hf i)
  have sep (i j : Fin 4) (hij : i ≠ j) : x i ≠ x j := by
    have h := hslope i
    unfold slope at h
    rw [mul_assoc (3:ℂ) (a-b), ds] at h
    intro e
    fin_cases i <;> fin_cases j <;>
      first | exact hij rfl | (simp [x] at e h; simp [e] at h)
  refine ⟨x,fun i j h => by_contra fun hne => sep i j hne h,hf,?_⟩
  simp only [Fin.sum_univ_succ, x]
  simp
  linear_combination sm

theorem four_cubes_explicit {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hs : (a-b)^2 = 1) (hw : a+b ≠ 0) :
    ∃ u : Fin 4 → ℂ, Function.Injective (fun i => (u i)^3) ∧
      (∀ i, Fibre a b ((u i)^3)) ∧ ∑ i, (u i)^3 = (a-b)*(8*(a+b)) := by
  obtain ⟨x,hx,hf,hv⟩ := four_roots_explicit ha hb hs hw
  let u := fun i => (x i)^((3:ℂ)⁻¹)
  have eq (i) : (u i)^3 = x i := by simp [u]
  refine ⟨u, ?_, ?_, ?_⟩
  · intro i j h
    simp only [eq] at h
    exact hx h
  · intro i; rw [eq]; exact hf i
  · simp only [eq,hv]

/-- Four distinct listed roots exhaust the quartic, without invoking the FTA. -/
theorem quartic_exhaust {a b : ℂ} (hs : (a-b)^2=1) (hw : a+b ≠ 0)
    (u : Fin 4 → ℂ) (hi : Function.Injective (fun i => (u i)^3))
    (hf : ∀ i, Fibre a b ((u i)^3)) (x : ℂ) (hx : Fibre a b x) :
    ∃ i, (u i)^3 = x := by
  have hsign : a-b ≠ 0 := fun h => by simp [h] at hs
  have hW := mul_ne_zero hsign (mul_ne_zero (by norm_num : (8:ℂ) ≠ 0) hw)
  obtain ⟨p,q,r,s,_,eq,_⟩ := linear_factors hW
  let y : Fin 4 → ℂ := ![p,q,r,s]
  have cover (z : ℂ) (hz : Fibre a b z) : ∃ j, y j = z := by
    rw [← quartic_iff hs] at hz
    unfold quartic at hz
    rw [eq] at hz
    simp only [mul_eq_zero, sub_eq_zero] at hz
    rcases hz with ((h|h)|h)|h
    · exact ⟨0,h.symm⟩
    · exact ⟨1,h.symm⟩
    · exact ⟨2,h.symm⟩
    · exact ⟨3,h.symm⟩
  obtain ⟨σ,hσ⟩ := Classical.axiomOfChoice (fun i => cover _ (hf i))
  have inj : Function.Injective σ := by
    intro i j h
    apply hi
    exact (hσ i).symm.trans ((congrArg y h).trans (hσ j))
  obtain ⟨k,hk⟩ := cover x hx
  obtain ⟨i,hii⟩ := Finite.surjective_of_injective inj k
  exact ⟨i,(hσ i).symm.trans ((congrArg y hii).trans hk)⟩

theorem choose_zeta : ∃ ζ : ℂ, ζ^3 = 1 ∧ ζ ≠ 1 := by
  obtain ⟨ζ,t,ht,hp⟩ := quadratic_pair 1 1
  have h : ζ^2+ζ+1=0 := by linear_combination ζ*ht - hp
  refine ⟨ζ, ?_, ?_⟩
  · linear_combination (ζ-1)*h
  · intro he; norm_num [he] at h

theorem zeta_square {ζ : ℂ} (hz : ζ^3=1) (hn : ζ ≠ 1) :
    ζ^2+ζ+1=0 := by
  apply (mul_eq_zero.mp
    (show (ζ-1)*(ζ^2+ζ+1)=0 from by linear_combination hz)).resolve_left
  exact sub_ne_zero.mpr hn

noncomputable def branches (ζ : ℂ) (u : Fin 4 → ℂ) (k : Fin 4 × Fin 3) :=
  u k.1 * ζ ^ k.2.val

theorem branches_spec {a b ζ : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hs : (a-b)^2=1)
    (hw : a+b ≠ 0) (hz : ζ^3 = 1) (hn : ζ ≠ 1)
    (u : Fin 4 → ℂ) (hi : Function.Injective (fun i => (u i)^3))
    (hf : ∀ i, Fibre a b ((u i)^3)) :
    Function.Injective (branches ζ u) ∧
      ∀ v : ℂ, Fibre a b (v^3) ↔ ∃ k, branches ζ u k = v := by
  have hb3 (k : Fin 4 × Fin 3) : (branches ζ u k)^3 = (u k.1)^3 := by
    unfold branches
    rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, hz, one_pow, mul_one]
  have hz0 : ζ ≠ 0 := by intro h; simp [h] at hz
  have hz2 : ζ^2 ≠ 1 := by
    intro h
    rw [pow_succ,h,one_mul] at hz
    exact hn hz
  have hz1 : ζ^2 ≠ ζ := by
    intro h
    exact hn (mul_left_cancel₀ hz0 (by rw [← sq,h,mul_one]))
  constructor
  · rintro ⟨i,j⟩ ⟨i',j'⟩ hh
    have same : i = i' := hi ((hb3 (i,j)).symm.trans
      ((congrArg (fun z => z^3) hh).trans (hb3 (i',j'))))
    subst i'
    have hu : u i ≠ 0 := fun h => (avoid ha hb hs (hf i)).1 (by simp [h])
    have he := mul_left_cancel₀ hu hh
    change ζ^j.val = ζ^j'.val at he
    have h : j = j' := by
      fin_cases j <;> fin_cases j' <;>
        first | rfl | (norm_num [hz1,hz2,hn,Ne.symm hz1,Ne.symm hz2,Ne.symm hn] at he)
    rw [h]
  · intro v
    constructor
    · intro hv
      obtain ⟨i,h⟩ := quartic_exhaust hs hw u hi hf _ hv
      have hc : (v-u i)*(v-u i*ζ)*(v-u i*ζ^2)=0 := by
        linear_combination -h - (v^2*u i)*(zeta_square hz hn) +
          v*(u i)^2*ζ*(zeta_square hz hn) - (u i)^3*hz
      simp only [mul_eq_zero,sub_eq_zero] at hc
      rcases hc with (e|e)|e
      · exact ⟨(i,0),by simp [branches,e]⟩
      · exact ⟨(i,1),by simp [branches,e]⟩
      · exact ⟨(i,2),by simp [branches,e]⟩
    · rintro ⟨k,rfl⟩
      rw [hb3]
      exact hf k.1


open scoped ComplexConjugate

theorem norm_zeta {ζ : ℂ} (hz : ζ^3=1) : ‖ζ‖ = 1 := by
  have hx := congrArg (fun z : ℂ => ‖z‖) hz
  dsimp at hx
  rw [norm_pow, norm_one] at hx
  have hpos : 0 < ‖ζ‖^2 + ‖ζ‖ + 1 := by nlinarith [norm_nonneg ζ]
  have hzero : (‖ζ‖-1)*(‖ζ‖^2+‖ζ‖+1) = 0 := by linear_combination hx
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hpos.ne')

/-- The real Gram form before division by √3. -/
noncomputable def gram (x y : ℂ) : ℝ :=
  (2*(x*conj x+y*conj y)+x*conj y+y*conj x).re

theorem gram_formula {ζ : ℂ} (hz : ζ^3 = 1) (hn : ζ ≠ 1) (u : ℂ) :
    gram (1-u) (ζ-ζ^2*u) = 3*(1+‖u‖^2) := by
  have hzn : ζ ≠ 0 := by intro h; simp [h] at hz
  have hc : conj ζ = ζ^2 := by
    apply mul_left_cancel₀ hzn
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_zeta hz, one_pow,
        Complex.ofReal_one, ← pow_succ', hz]
  have hc' : conj (ζ^2) = ζ := by rw [← hc, starRingEnd_self_apply]
  have eq : 2*((1-u)*conj (1-u)+(ζ-ζ^2*u)*conj (ζ-ζ^2*u)) +
      (1-u)*conj (ζ-ζ^2*u)+(ζ-ζ^2*u)*conj (1-u) = 3*(1+u*conj u) := by
    rw [map_sub,map_one,map_sub,map_mul,hc',hc]
    linear_combination (2*u*conj u*ζ - u*conj u - 2*u*ζ^2 + 2*u*ζ - 2*u -
      2*conj u + 2*ζ - 1) * zeta_square hz hn
  unfold gram
  rw [eq, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  norm_num
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

theorem gram_positive {ζ : ℂ} (hz : ζ^3 = 1) (hn : ζ ≠ 1) (u : ℂ) :
    0 < gram (1-u) (ζ-ζ^2*u) := by
  rw [gram_formula hz hn]
  positivity

/-- Logarithm of the Gram norm of a mark. -/
noncomputable def archMark (ζ u : ℂ) : ℝ :=
  Real.log (Real.sqrt (gram (1-u) (ζ-ζ^2*u) / Real.sqrt 3))

theorem mark_log {ζ : ℂ} (hz : ζ^3 = 1) (hn : ζ ≠ 1) (u : ℂ) :
    archMark ζ u = Real.log 3/4 + Real.log (1+‖u‖^2)/2 := by
  unfold archMark
  rw [Real.log_sqrt (by have hp := gram_positive hz hn u; positivity),
      Real.log_div (gram_positive hz hn u).ne' (by positivity),
      gram_formula hz hn, Real.log_mul (by norm_num) (by positivity),
      Real.log_sqrt (by norm_num)]
  ring

/-- All twelve marks are counted. Each of the four cube roots is
    multiplied by each of the three roots of unity. -/
theorem mean_of_twelve {ζ : ℂ} (hz : ζ^3 = 1) (hn : ζ ≠ 1) (u : Fin 4 → ℂ) :
    (∑ k : Fin 4 × Fin 3, archMark ζ (branches ζ u k))/12 = archMean u := by
  rw [Fintype.sum_prod_type]
  simp only [mark_log hz hn, branches, norm_mul, norm_pow, norm_zeta hz,
    one_pow, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, archMean]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_eq_mul_inv, ← Finset.sum_mul]
  norm_num
  ring


/-- Geometry and Archimedean contribution of the entire fibre, for any
    enumeration of the four distinct cubes. -/
theorem all_marks {a b ζ : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hs : (a-b)^2=1)
    (hw : a+b ≠ 0) (hb8 : 8 < ‖b‖) (hz : ζ^3 = 1) (hn : ζ ≠ 1)
    (u : Fin 4 → ℂ) (hi : Function.Injective (fun i => (u i)^3))
    (hf : ∀ i, Fibre a b ((u i)^3)) :
    Function.Injective (branches ζ u) ∧
      (∀ v : ℂ, Fibre a b (v^3) ↔ ∃ k, branches ζ u k = v) ∧
      (∀ k, 1-branches ζ u k ≠ 0 ∧
        ¬∃ r : ℝ, ζ - ζ^2*branches ζ u k = r*(1-branches ζ u k)) ∧
      (∑ k, archMark ζ (branches ζ u k)) = 12 * archMean u := by
  obtain ⟨inj, full⟩ := branches_spec ha hb hs hw hz hn u hi hf
  refine ⟨inj, full, ?_, ?_⟩
  · intro k
    exact mark_nonreal hs hb8 ((full _).mpr ⟨k,rfl⟩) hz hn
  · linarith only [mean_of_twelve hz hn u]

end Twelve.Cover
