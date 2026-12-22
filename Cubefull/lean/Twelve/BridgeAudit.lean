import Twelve.Pointwise

/-!
Independent checks on the local, unpublished paired revision.
Use Lean 4.19.0 in the accompanying project. No native evaluation is
imported here. These are checks of implications, with explicit parameters.
They do not construct the Fontaine ring or prove the spectral inequality.
-/
namespace BridgeAudit
open Twelve Twelve.Paper Finset
noncomputable section

/-- A pointwise inequality for EVERY independent choice controls the sum of
the suprema. The local weights must be positive to deduce boundedness.
No optimizer is assumed. The index is the set of places over the finite T. -/
theorem independent_caps {ι : Type} [Fintype ι]
    (S : ι → Set ℝ) (w : ι → ℝ) (C : ℝ)
    (nonempty : ∀ i, (S i).Nonempty) (pos : ∀ i, 0 < w i)
    (point : ∀ t : ι → ℝ, (∀ i, t i ∈ S i) → ∑ i, w i * t i ≤ C) :
    (∀ i, BddAbove (S i)) ∧ (∀ i t, t ∈ S i → t ≤ sSup (S i)) ∧
    (∑ i, w i * sSup (S i)) ≤ C := by
  classical
  choose z hz using nonempty
  have bd : ∀ i, BddAbove (S i) := by
    intro i
    refine ⟨(C - ∑ j, w j * z j) / w i + z i, ?_⟩
    intro x hx
    let f := fun j => if j = i then x else z j
    have mem : ∀ j, f j ∈ S j := by
      intro j
      by_cases h : j = i
      · subst j; simpa [f] using hx
      · simpa [f,h] using hz j
    have eq : ∑ j, w j * f j = (∑ j, w j * z j) + w i * (x-z i) := by
      calc
        _ = ∑ j, (w j * z j + if j = i then w i * (x-z i) else 0) := by
          apply sum_congr rfl
          intro j _
          by_cases h : j = i
          · subst j; simp [f]; ring
          · simp [f,h]
        _ = _ := by simp [sum_add_distrib]
    have h := point f mem
    rw [eq] at h
    change x ≤ (C - ∑ j, w j * z j) / w i + z i
    rw [← sub_le_iff_le_add, le_div_iff₀ (pos i),mul_comm]
    linarith
  refine ⟨bd,fun i _ ht => le_csSup (bd i) ht,?_⟩
  by_contra! h
  let δ := ((∑ i, w i * sSup (S i)) - C) / ((∑ i, w i) + 1)
  have den : 0 < (∑ i, w i) + 1 :=
    add_pos_of_nonneg_of_pos (sum_nonneg fun i _ => (pos i).le) zero_lt_one
  have hd : 0 < δ := div_pos (sub_pos.mpr h) den
  have hd' : δ * ((∑ i, w i) + 1) = (∑ i, w i * sSup (S i)) - C :=
    div_mul_cancel₀ _ den.ne'
  have approx : ∀ i, ∃ t ∈ S i, sSup (S i) - δ < t :=
    fun i => exists_lt_of_lt_csSup ⟨z i,hz i⟩ (sub_lt_self _ hd)
  choose f hm hf using approx
  have t : (∑ i, w i * sSup (S i)) ≤ (∑ i, w i * f i) + (∑ i, w i)*δ := by
    rw [sum_mul, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith [hf i]) (pos i).le
  linarith only [t,point f hm,hd',hd]

/-- This is the exact normalization which suffices for the universally
quantified integral clause. It does not assume an upper bound on joint. -/
def from_trials {r cap : ℝ} (M : Paired.Model r)
    (h : ∀ u v, M.Bounds u v → Paired.trial r u v / (3/2) ≤ cap) :
    Paired.Input r cap where
  M := M
  integrate := by
    intro u v L U S R hb hl hu hs hm
    obtain ⟨a,b,c,d⟩ := Paired.masses r u v
    rw [WeightedIntegral.unique (by norm_num) hl a,
      WeightedIntegral.unique (by norm_num) hu b,
      WeightedIntegral.unique (by norm_num) hs c,
      WeightedIntegral.unique (by norm_num) hm d]
    have H := h u v hb
    unfold Paired.trial at H
    linarith only [H]

theorem numerical_separation :
    joint (4/3) = -5/9 ∧ joint (5/6) = -11/36 ∧ joint (4/3) < joint (5/6) := by
  norm_num [joint,min_def]

section Sixth
variable {K J : Type} [Field K] [CharZero K] [CommRing J] {ν : LocalOrder K}

omit [CharZero K] in
private theorem order_of_product {u v : K} {d e : ℝ}
    (hu : ν.Holds u d) (h : ν.Holds (u*v) e) : ν.Holds v (e-d) := by
  have hv := right_ne_zero_of_mul h.1
  have eq := h.2
  rw [ν.mul hu.1 hv,hu.2] at eq
  exact ⟨hv,by linarith⟩

/-- The extra input about L(3) is the exact order from [B, Lemma 4.1].
It does not follow from the one-sided ratlog bound of Coefficients. -/
theorem sixth_root (C : Coefficients 3 ν J) {U : K} (h : U^6 = 3)
    (h3 : ν.Holds (C.L 3) (-1)) :
    ν.Holds (U^3) (1/2) ∧ ν.Holds (U^3 * (3 * C.L U)) (-1/2) ∧
    ν.Holds U (1/6) ∧ ν.Holds (U*C.L U) (-11/6) ∧
    ¬ ∃ dx, C.A.bracket (U^3) dx ∈ C.A.I ∧ ν.Deep dx 0 := by
  have t3 : ν.v 3 = 1 := by rw [C.rules.v3, if_pos rfl]
  have u0 : U ≠ 0 := by intro hn; rw [hn] at h; norm_num at h
  have u6 := ν.power u0 6
  rw [h,t3] at u6
  norm_num at u6
  have tu : ν.Holds U (1/6) := ⟨u0,by linarith⟩
  have tx : ν.Holds (U^3) (1/2) := by convert ν.holds_pow tu 3 using 1; norm_num
  have vx := C.valid_cube (C.exact_rep u0)
  have v3 := C.valid_mul vx vx
  rw [show U^3*U^3 = 3 by rw [← pow_add]; exact h,
      show 3 * C.L U + 3 * C.L U = 6 * C.L U by ring] at v3
  have t6 : ν.Holds 6 1 := by
    have eq := ν.mul (by norm_num : (2:K) ≠ 0) (by norm_num : (3:K) ≠ 0)
    rw [ν.order2_at_three t3,t3,show (2:K)*3=6 by norm_num] at eq
    exact ⟨by norm_num,by linarith⟩
  have h6 := ν.preserve h3 (Jet.deep_neg v3.2) (by norm_num)
  rw [show C.L 3 + -(C.L 3 - 6*C.L U) = 6*C.L U by ring] at h6
  have tl : ν.Holds (C.L U) (-2) := by
    convert order_of_product t6 h6 using 1; norm_num
  have hx : ν.Holds (U^3*(3*C.L U)) (-1/2) := by
    convert ν.holds_mul tx (ν.holds_mul (show ν.Holds 3 1 from ⟨by norm_num,t3⟩) tl)
      using 1; norm_num
  refine ⟨tx,hx,tu,?_,?_⟩
  · convert ν.holds_mul tu tl using 1; norm_num
  · rintro ⟨dx,ix,hd⟩
    have ib := C.integral_rep vx (ν.deepen (ν.lo tx) (by norm_num))
    have e := C.A.izero (C.A.isub ib ix) (sub_self _)
    have d := ν.lower_add e hd
    rw [sub_add_cancel] at d
    exact (by norm_num : ¬ (0:ℝ) ≤ -1/2) (hx.2 ▸ d.resolve_left hx.1)

/-- Recover the exact negative order from the first-order chart identity.
The correction has strictly larger valuation than the U term. -/
theorem chart_exact (A : Jet ν J) {U ζ s dU dz ds : K}
    (h3 : ν.v 3 = 1) (hu : ν.Holds U (1/6)) (hd : ν.Holds dU (-11/6))
    (hz : ζ^2+ζ+1=0) (hs : s*(1-U) = ζ-ζ^2*U)
    (iu : A.bracket U dU ∈ A.I) (iz : A.bracket ζ dz ∈ A.I)
    (isb : A.bracket s ds ∈ A.I) : ν.Holds ds (-4/3) ∧
    Paired.loss ν ds > 1/2+2*(1/2)/3 := by
  have h1 : ν.Holds (1-U) 0 := by
    rw [sub_eq_add_neg]
    simpa only [ν.unitOrder] using ν.add_small one_ne_zero (neg_ne_zero.mpr hu.1)
      (by rw [ν.unitOrder,ν.neg,hu.2]; norm_num)
  have h2 : ν.Holds (1+U) 0 := by
    simpa only [ν.unitOrder] using ν.add_small one_ne_zero hu.1 (by rw [ν.unitOrder,hu.2]; norm_num)
  obtain ⟨hc,hz'⟩ := A.cyclo h3 hz iz
  have he : (1-U)*(s+1+ζ) = 1+2*ζ := by linear_combination hs - U*hz
  rw [← he] at hc
  have hρ := order_of_product h1 hc
  have main := ν.holds_mul hd hρ
  have other := ν.deep_mul hz' (ν.lo h2)
  have sum := ν.preserve main other (by norm_num)
  have i1 : A.bracket (1:K) 0 ∈ A.I := by simpa using A.iconst 1
  have exp : s*(1-U) - (ζ+(1+ζ)*U) = 0 := by linear_combination hs - U*hz
  have ie : A.bracket (s*(1-U) - (ζ+(1+ζ)*U))
      ((1-U)*ds - (dU*(s+1+ζ)+dz*(1+U))) ∈ A.I := by
    convert A.isub (A.imul isb (A.isub i1 iu)) (A.iadd iz (A.imul (A.iadd i1 iz) iu)) using 2
    ring
  have exactSum := ν.preserve sum (A.izero ie exp) (by norm_num)
  rw [add_sub_cancel] at exactSum
  have hds : ν.Holds ds (-4/3) := by
    convert order_of_product h1 exactSum using 1; norm_num
  refine ⟨hds,?_⟩
  rw [Paired.loss,if_neg hds.1,hds.2]
  norm_num [max_def]
end Sixth

section Witnesses
open Paired
attribute [local instance] Paired.Model.ringW Paired.Model.domainW Paired.Model.fieldF

/-- For r>1 the two upper bounds in Model.large are attained separately.
Onto follows in the intended ring from surjectivity of θ onto the integers
and the Frobenius automorphism. No spectral comparison is used here. -/
theorem high_loss_optimal {r : ℝ} (M : Model r) (hr : 1 < r)
    (onto : ∀ t : M.F, M.ν.Deep t 0 → ∃ y, M.θ (M.φ y) = t)
    {u v : ℝ} (bounds : M.Bounds u v) : u ≤ 1 ∧ v ≤ 1-r := by
  have hd := M.D_order (by linarith)
  have hi : M.ν.Holds (1/M.D) r := by
    refine ⟨div_ne_zero one_ne_zero hd.1,?_⟩
    rw [M.ν.quotient one_ne_zero hd.1,M.ν.unitOrder,hd.2]
    ring
  have hint := M.ν.deepen (M.ν.lo hi) M.nonneg
  let H := M.θ (M.φ (M.br (1/M.D)))
  let b := M.θ (M.φ M.ξ)
  let a := M.θ M.a
  let Y := fun y => M.θ (M.φ y)
  let z := fun y w => -(M.br (1/M.D)*y) + M.ξ*w
  have hH : M.ν.Holds H (3*r) := by
    unfold H
    rw [M.br_cube _ hint]
    simpa using M.ν.holds_pow hi 3
  have hb : M.ν.Holds b 1 := M.b_order
  have ha : M.ν.Deep a 0 := M.integral _
  have hbase : M.ν.Holds (b-a*H) 1 := by
    rw [sub_eq_add_neg]
    exact M.ν.preserve hb (Jet.deep_neg (M.ν.deep_mul ha (M.ν.lo hH))) (by linarith)
  have lower (y w : M.W) : M.θ y + M.D * M.θ (z y w) = 0 := by
    unfold z
    rw [map_add,map_neg,map_mul,map_mul,M.ξ_zero,M.br_eval _ hint]
    have n := hd.1
    field_simp
    ring
  have fz (y w : M.W) : Y (z y w) = -(H*Y y)+b*Y w := by
    unfold Y z H b
    simp only [map_add,map_neg,map_mul]
  have raw (y w : M.W) : M.θ (M.raw y (z y w)) =
      (b-a*H)*Y y + a*b*Y w := by
    change M.θ (M.φ M.ξ * M.φ y + M.a * M.φ (z y w)) = _
    rw [map_add,map_mul,map_mul]
    change b*Y y + a*Y (z y w) = _
    rw [fz]
    ring
  constructor
  · have t := (bounds 1 (z 1 0) (lower 1 0)).1
    rw [raw] at t
    simp only [Y,map_zero,map_one,mul_one,mul_zero,add_zero] at t
    exact (t.resolve_left hbase.1).trans hbase.2.le
  let T := -(a*b)/(b-a*H)
  have small : M.ν.Deep T 0 := by
    have hx : M.ν.Deep ((b-a*H)*T) (0+1) := by
      rw [show (b-a*H)*T = -(a*b) by unfold T; rw [mul_comm, div_mul_cancel₀ _ hbase.1]]
      exact Jet.deep_neg (M.ν.deep_mul ha (M.ν.lo hb))
    simpa using M.ν.cancel_error hbase hx
  obtain ⟨y,hy⟩ := onto T small
  change Y y = T at hy
  have hz : M.θ (M.raw y (z y 1)) = 0 := by
    rw [raw,hy,show Y 1 = 1 by simp [Y]]
    unfold T
    field_simp [hbase.1]
    ring
  obtain ⟨q,hq⟩ := M.kernel _ hz
  have hz1 : M.ν.Holds (Y (z y 1)) 1 := by
    rw [fz,hy,show Y 1 = 1 by simp [Y],mul_one,add_comm]
    exact M.ν.preserve hb (Jet.deep_neg (M.ν.deep_mul (M.ν.lo hH) small)) (by linarith)
  have sec := (bounds y (z y 1) (lower y 1)).2 q hq
  have hs := M.ν.preserve (M.ν.holds_mul hd hz1) (M.integral q) (by linarith)
  rw [add_comm] at sec
  exact (sec.resolve_left hs.1).trans (by rw [hs.2]; linarith)

theorem wrong_trial {r : ℝ} (M : Model r) (hr : r = 4/3)
    (onto : ∀ t : M.F, M.ν.Deep t 0 → ∃ y, M.θ (M.φ y) = t)
    {u v : ℝ} (bounds : M.Bounds u v) :
    Paired.trial r u v / (3/2) ≤ -5/9 ∧ (-5/9:ℝ) < joint (5/6) := by
  obtain ⟨a,b⟩ := high_loss_optimal M (by linarith) onto bounds
  unfold Paired.trial
  exact ⟨by linarith,by rw [numerical_separation.2.1]; norm_num⟩

/-- Apply the tests to an actual FarChart argument for x²=3.
The model may be supplied at this root, yet the witness requested by
Earn.far cannot exist. No assumption on the cap is needed. -/
theorem far_boundary {K J : Type} [Field K] [CharZero K] [CommRing J]
    {ν : LocalOrder K} (C : Coefficients 3 ν J) {x : K} {cap : ℝ}
    (h3 : ν.Holds (C.L 3) (-1)) (hx : x^2 = 3)
    (F : FarChart C.rules x cap) :
    ν.Holds x (1/2) ∧
    (¬ ∃ dx, C.A.bracket x dx ∈ C.A.I ∧ ν.Deep dx 0) ∧
    Paired.loss ν F.ds = 4/3 ∧
    ((∀ t : F.slots.M.F, F.slots.M.ν.Deep t 0 →
      ∃ y, F.slots.M.θ (F.slots.M.φ y) = t) →
    ∀ u v, F.slots.M.Bounds u v →
      Paired.trial (Paired.loss ν F.ds) u v / (3/2) ≤ -5/9 ∧
      (-5/9:ℝ) < joint (5/6)) := by
  have hu : F.U^6 = 3 := by
    rw [show (6:ℕ) = 3*2 by decide, pow_mul, F.hu,hx]
  obtain ⟨tx,_,tu,td,bad⟩ := sixth_root C hu h3
  rw [F.hu] at tx bad
  have t3 : ν.v 3 = 1 := by rw [C.rules.v3,if_pos rfl]
  have iu := C.integral tu.1 (ν.deepen (ν.lo tu) (by norm_num))
  obtain ⟨hs,_⟩ := chart_exact C.A t3 tu td F.hz F.hs iu F.iz F.isInt
  have e : Paired.loss ν F.ds = 4/3 := by
    rw [Paired.loss,if_neg hs.1,hs.2]
    norm_num [max_def]
  exact ⟨tx,bad,e,fun onto _ _ bounds => wrong_trial F.slots.M e onto bounds⟩

end Witnesses
end
end BridgeAudit
