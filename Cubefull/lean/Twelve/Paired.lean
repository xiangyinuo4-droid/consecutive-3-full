import Twelve.Integral
import Twelve.Reciprocal
import Twelve.Spectral

/-!
Zero-weight pairs at 3, after [B, §4.4, Lemma 4.2(ii)].
The ring model is abstract. The construction of Ainf, the identification of the
slot readings with the spectral problem and the global inequality remain external.
The bound on the SECOND upper reading is proved here, before integration.
-/
namespace Twelve.Paired
noncomputable section
open scoped Classical

/-- The negative part of a valuation. Never evaluate v(0) for a loss. -/
def loss {F : Type} [Field F] (ν : LocalOrder F) (d : F) : ℝ :=
  if d = 0 then 0 else max 0 (-ν.v d)

theorem loss_nonneg {F : Type} [Field F] (ν : LocalOrder F) (d : F) :
    0 ≤ loss ν d := by
  unfold loss
  split
  · exact le_rfl
  · exact le_max_left _ _

theorem loss_le {F : Type} [Field F] {ν : LocalOrder F} {d : F} {l : ℝ}
    (hl : 0 ≤ l) (hd : ν.Deep d (-l)) : loss ν d ≤ l := by
  unfold loss
  split
  · exact hl
  · rename_i h
    exact max_le hl (by linarith [hd.resolve_left h])

/-- W models the integral domain Ainf, before reduction modulo ξ². F models C₃.
The bracket function is used only on integral inputs. Divisibility concerns
Frobenius images of brackets, NOT arbitrary elements of W. -/
structure Model (r : ℝ) where
  W : Type
  F : Type
  [ringW : CommRing W]
  [domainW : IsDomain W]
  [fieldF : Field F]
  ν : LocalOrder F
  θ : W →+* F
  φ : W →+* W
  ξ : W
  π : W
  a : W
  D : F
  br : F → W
  integral : ∀ z, ν.Deep (θ z) 0
  ξ_ne : ξ ≠ 0
  ξ_zero : θ ξ = 0
  kernel : ∀ z, θ z = 0 → ξ ∣ z
  π_order : ν.Holds (θ π) 1
  φξ : φ ξ = π - π^3 + ξ
  br_eval : ∀ z, ν.Deep z 0 → θ (br z) = z
  br_cube : ∀ z, ν.Deep z 0 → θ (φ (br z)) = z^3
  br_dvd : ∀ z, z ≠ 0 → 1 ≤ 3 * ν.v z → π ∣ φ (br z)
  loss_eq : loss ν D = r

attribute [local instance] Model.ringW Model.domainW Model.fieldF

namespace Model
variable {r : ℝ} (M : Model r)

/-- The upper output before the explicit ξD term. -/
def raw (y z : M.W) : M.W := M.φ M.ξ * M.φ y + M.a * M.φ z

/-- A uniform bound on the first reading, then on the second on its kernel.
The variables y,z are the lower-kernel parameters called y,y₂ in [B]. -/
def Bounds (u v : ℝ) : Prop :=
  ∀ y z : M.W, M.θ y + M.D * M.θ z = 0 →
    M.ν.Deep (M.θ (M.raw y z)) u ∧
    ∀ q : M.W, M.raw y z = M.ξ*q →
      M.ν.Deep (M.θ q + M.D * M.θ (M.φ z)) v

include M in
theorem nonneg : 0 ≤ r := M.loss_eq ▸ loss_nonneg M.ν M.D

theorem D_lower : M.ν.Deep M.D (-r) := by
  by_cases hd : M.D = 0
  · exact Or.inl hd
  have h := M.loss_eq
  rw [loss, if_neg hd] at h
  exact Or.inr (by linarith [le_max_right (0:ℝ) (-M.ν.v M.D)])

theorem D_order (hr : 0 < r) : M.ν.Holds M.D (-r) := by
  have he := M.loss_eq
  have hd : M.D ≠ 0 := by
    intro h
    rw [loss, if_pos h] at he
    linarith
  rw [loss, if_neg hd] at he
  refine ⟨hd,?_⟩
  rcases max_choice (0:ℝ) (-M.ν.v M.D) with h|h <;> linarith

theorem b_order : M.ν.Holds (M.θ (M.φ M.ξ)) 1 := by
  rw [M.φξ,map_add,M.ξ_zero,add_zero,map_sub,map_pow,sub_eq_add_neg]
  have h := M.ν.holds_pow M.π_order 3
  have h' : M.ν.Deep (-(M.θ M.π ^ 3)) 3 :=
    Jet.deep_neg (by simpa using M.ν.lo h)
  exact M.ν.preserve M.π_order h' (by norm_num)

/-- The Frobenius estimate (4.12) from the integral bracket decomposition. -/
theorem frobenius (z : M.W) (hz : M.ν.Deep (M.θ z) r) :
    M.ν.Deep (M.θ (M.φ z)) (min 1 (3*r)) := by
  obtain ⟨w,hw⟩ := M.kernel (z - M.br (M.θ z)) (by
    rw [map_sub,M.br_eval _ (M.integral _),sub_self])
  have he : z = M.br (M.θ z) + M.ξ*w := by linear_combination hw
  have hc : M.ν.Deep ((M.θ z)^3) (3*r) := by
    rw [show (3:ℝ)*r = r+r+r by ring, pow_succ, pow_two]
    exact M.ν.deep_mul (M.ν.deep_mul hz hz) hz
  rw [he,map_add,map_mul,map_add,map_mul,M.br_cube _ (M.integral _)]
  exact M.ν.lower_add (M.ν.deepen hc (min_le_right _ _))
    (M.ν.deepen (M.ν.deep_mul (M.ν.lo M.b_order) (M.integral _)) (by
      rw [add_zero]; exact min_le_left _ _))

theorem lower_depth (y z : M.W) (h : M.θ y + M.D * M.θ z = 0) :
    M.ν.Deep (M.θ z) r := by
  rcases M.nonneg.eq_or_lt with hr|hr
  · exact M.ν.deepen (M.integral z) hr.ge
  have hd : M.ν.Deep (M.D * M.θ z) 0 := by
    rw [eq_neg_of_add_eq_zero_right h]
    exact Jet.deep_neg (M.integral y)
  simpa using M.ν.cancel_error (M.D_order hr) hd

/-- First upper pivot, for either range of the loss. -/
theorem first (y z : M.W) (h : M.θ y + M.D * M.θ z = 0) :
    M.ν.Deep (M.θ (M.raw y z)) (min 1 (3*r)) := by
  have hc := M.frobenius z (M.lower_depth y z h)
  rw [raw,map_add,map_mul,map_mul]
  exact M.ν.lower_add
    (M.ν.deepen (M.ν.deep_mul (M.ν.lo M.b_order) (M.integral _)) (by
      rw [add_zero]; exact min_le_left _ _))
    (by simpa using M.ν.deep_mul (M.integral M.a) hc)

/-- After division by ξ, a factor π survives in the quotient.
This cancellation takes place in W, never in the square-zero quotient. -/
theorem retained_factor (E q : M.W) (hπ : M.π ∣ E) (he : E = M.ξ*q) :
    M.π ∣ q := by
  obtain ⟨w, hw⟩ := hπ
  have hz : M.θ w = 0 := by
    apply (mul_eq_zero.mp (show M.θ M.π * M.θ w = 0 by
      rw [← map_mul,← hw,he,map_mul,M.ξ_zero,zero_mul])).resolve_left M.π_order.1
  obtain ⟨j,hj⟩ := M.kernel w hz
  have eq : q = M.π*j := by
    apply mul_left_cancel₀ M.ξ_ne
    rw [← he,hw,hj]
    ring
  exact ⟨j,eq⟩

theorem retained (E q : M.W) (hπ : M.π ∣ E) (he : E = M.ξ*q) :
    M.ν.Deep (M.θ q) 1 := by
  obtain ⟨j,eq⟩ := M.retained_factor E q hπ he
  rw [eq,map_mul]
  simpa using M.ν.deep_mul (M.ν.lo M.π_order) (M.integral j)

/-- The weaker estimate uses only integrality of q and the Frobenius bound. -/
theorem coarse : M.Bounds (min 1 (3*r)) (min 0 (-r + min 1 (3*r))) := by
  intro y z h
  have hc := M.frobenius z (M.lower_depth y z h)
  exact ⟨M.first y z h, fun q _ => M.ν.lower_add
    (M.ν.deepen (M.integral q) (min_le_left _ _))
    (M.ν.deepen (M.ν.deep_mul M.D_lower hc) (min_le_right _ _))⟩

theorem small (hr : r ≤ 1/3) : M.Bounds (3*r) 0 := by
  intro y z h
  have hf := M.first y z h
  have hc := M.frobenius z (M.lower_depth y z h)
  rw [min_eq_right (by linarith : 3*r ≤ 1)] at hf hc
  refine ⟨hf,fun q _ => M.ν.lower_add (M.integral q) ?_⟩
  exact M.ν.deepen (M.ν.deep_mul M.D_lower hc) (by linarith [M.nonneg])

/-- The second lower kernel equation allows z = -[1/D] y + ξw.
Only the bracket h=φ([1/D]) is compared with π by bracket divisibility. -/
theorem decompose (hr : 1/3 < r) (y z : M.W)
    (hk : M.θ y + M.D * M.θ z = 0) :
    ∃ H Z : M.W, M.π ∣ H ∧ M.ν.Holds (M.θ H) (3*r) ∧
      M.φ z = -(H * M.φ y) + M.φ M.ξ * Z := by
  have hd := M.D_order (by linarith)
  have hi : M.ν.Holds (1/M.D) r := by
    refine ⟨div_ne_zero one_ne_zero hd.1,?_⟩
    rw [M.ν.quotient one_ne_zero hd.1,M.ν.unitOrder,hd.2]
    ring
  have hint := M.ν.deepen (M.ν.lo hi) M.nonneg
  have hzero : M.θ (z + M.br (1/M.D)*y) = 0 := by
    rw [map_add,map_mul,M.br_eval _ hint]
    have hne := hd.1
    field_simp
    linear_combination hk
  obtain ⟨w,hw⟩ := M.kernel _ hzero
  refine ⟨M.φ (M.br (1/M.D)), M.φ w, M.br_dvd _ hi.1 (by rw [hi.2]; linarith), ?_, ?_⟩
  · rw [M.br_cube _ hint]
    simpa using M.ν.holds_pow hi 3
  · have he := congrArg M.φ hw
    rw [map_add,map_mul,map_mul] at he
    linear_combination he

/-- The kernel identity forces L*=Y*+a*Z* to have order at least 3r-1.
The integral part after division by ξ has order at least one. -/
theorem second (hr : 1/3 < r) (y z q : M.W)
    (hk : M.θ y + M.D * M.θ z = 0) (hq : M.raw y z = M.ξ*q) :
    M.ν.Deep (M.θ q + M.D * M.θ (M.φ z)) (min (3*r-1) (1-r)) := by
  obtain ⟨H,Z,hπ,hH,hz⟩ := M.decompose hr y z hk
  let L := M.φ y + M.a*Z
  let E := (M.π-M.π^3)*L - M.a*H*M.φ y
  have eq : M.φ M.ξ * L - M.a*H*M.φ y = M.ξ*q := by
    rw [← hq,raw,hz]
    unfold L
    ring
  have hE : E = M.ξ*(q-L) := by
    rw [M.φξ] at eq
    unfold E
    linear_combination eq
  have hdiv : M.π ∣ E := by
    refine dvd_sub (dvd_mul_of_dvd_left (dvd_sub (dvd_refl _) ?_) _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hπ _) _)
    exact dvd_pow_self _ (by decide)
  have hmain := M.retained E (q-L) hdiv hE
  have hL : M.ν.Deep (M.θ L) (3*r-1) := by
    have h := congrArg M.θ eq
    rw [map_sub,map_mul,map_mul,map_mul,map_mul,M.ξ_zero,zero_mul] at h
    apply M.ν.cancel_error M.b_order
    rw [sub_eq_zero.mp h]
    simpa using M.ν.deep_mul (M.ν.deep_mul (M.integral M.a) (M.ν.lo hH))
      (M.integral (M.φ y))
  have hc := M.frobenius z (M.lower_depth y z hk)
  rw [min_eq_left (by linarith : 1 ≤ 3*r)] at hc
  have hd := M.ν.deep_mul M.D_lower hc
  have he : M.θ q = M.θ (q-L) + M.θ L := by rw [map_sub]; ring
  rw [he]
  refine M.ν.lower_add (M.ν.lower_add (M.ν.deepen hmain ?_)
    (M.ν.deepen hL (min_le_left _ _))) (M.ν.deepen hd ?_)
  · exact (min_le_right _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

theorem large (hr : 1/3 < r) : M.Bounds 1 (min (3*r-1) (1-r)) := by
  intro y z h
  have h₀ := M.first y z h
  rw [min_eq_left (by linarith : 1 ≤ 3*r)] at h₀
  exact ⟨h₀,fun q hq => M.second hr y z q h hq⟩

end Model

/-- Pair contribution with the upper slot scaled by one third. -/
def pairBound (l : ℝ) := min 0 ((2-4*l)/3)

/-- Integrated numerator from two separate lower bounds u and v. -/
def trial (r u v : ℝ) := 1/4*(-r+(u+v)/3)-5/12*r

/-- The integral of a constant follows from telescoping for every tagged sum. -/
theorem interval (c a b : ℝ) :
    WeightedIntegral (fun _ => c) a b (c*(1/a-1/b)) := by
  intro ε he
  refine ⟨1,one_pos,?_⟩
  intro δ _ _ S hs
  have h : S = c*(1/a-1/b) := by
    induction hs with
    | box => rfl
    | join _ _ hl hr => rw [hl,hr]; ring
  rwa [h,sub_self,abs_zero]

/-- Integrate a lower sum, an upper sum, the isolated sum, and the order profile. -/
theorem masses (r u v : ℝ) :
    WeightedIntegral (fun _ => -r) 1 (4/3) (-r/4) ∧
    WeightedIntegral (fun _ => u+v) 3 4 ((u+v)/12) ∧
    WeightedIntegral (fun _ => -r) (4/3) 3 (-5*r/12) ∧
    WeightedIntegral (fun _ => (2:ℝ)) 1 4 (3/2) := by
  refine ⟨?_,?_,?_,?_⟩
  · convert interval (-r) 1 (4/3) using 1; ring
  · convert interval (u+v) 3 4 using 1; ring
  · convert interval (-r) (4/3) 3 using 1; ring
  · convert interval 2 1 4 using 1; ring

/-- Spectral input for arbitrary uniform bounds on the two readings.
The integrals and the bounds on the readings are evaluated inside Lean. -/
structure Input (r cap : ℝ) where
  M : Model r
  integrate : ∀ u v L U S R, M.Bounds u v →
    WeightedIntegral (fun _ => -r) 1 (4/3) L →
    WeightedIntegral (fun _ => u+v) 3 4 U →
    WeightedIntegral (fun _ => -r) (4/3) 3 S →
    WeightedIntegral (fun _ => (2:ℝ)) 1 4 R →
    L + U + S ≤ R*cap

theorem Input.score {r cap u v : ℝ} (I : Input r cap) (h : I.M.Bounds u v) :
    trial r u v ≤ 3/2*cap := by
  obtain ⟨hl,hu,hs,hm⟩ := masses r u v
  have ht := I.integrate u v _ _ _ _ h hl hu hs hm
  unfold trial
  linarith only [ht]

theorem sharp_identity (r : ℝ) :
    -r + (1 + min (3*r-1) (1-r))/3 = pairBound r := by
  unfold pairBound
  by_cases h : 3*r-1 ≤ 1-r
  · rw [min_eq_left h, min_eq_left (by linarith : (0:ℝ) ≤ (2-4*r)/3)]
    ring
  · rw [min_eq_right (le_of_not_ge h),
      min_eq_right (by linarith : (2-4*r)/3 ≤ (0:ℝ))]
    ring

theorem Input.bound {r cap l : ℝ} (I : Input r cap) (hr : r ≤ l) :
    joint l ≤ cap := by
  have h0 : 1/4 * pairBound r - 5/12*r ≤ 3/2*cap := by
    rcases le_or_gt r (1/3) with h|h
    · have ht := I.score (I.M.small h)
      unfold trial at ht
      unfold pairBound
      rw [min_eq_left (by linarith : (0:ℝ) ≤ (2-4*r)/3)]
      linarith
    · rw [← sharp_identity r]
      exact I.score (I.M.large h)
  have hm : pairBound l ≤ pairBound r :=
    min_le_min le_rfl (by linarith : (2-4*l)/3 ≤ (2-4*r)/3)
  change (1/4 * pairBound l - 5/12*l)/(3/2) ≤ cap
  linarith

/-- Comparison at the same actual loss r, before weakening to a larger l. -/
def truncated (r : ℝ) : ℝ :=
  trial r (min 1 (3*r)) (min 0 (-r + min 1 (3*r))) / (3/2)

theorem gain_formula {r : ℝ} (hr : 0 ≤ r) :
    joint r - truncated r = max 0 (min (3*r-1) (1-r)) / 18 := by
  unfold joint truncated trial
  rcases le_or_gt r (1/3) with ha|ha
  · rw [min_eq_right (by linarith : 3*r ≤ 1),
      min_eq_left (by linarith : (0:ℝ) ≤ -r+3*r),
      min_eq_left (by linarith : (0:ℝ) ≤ (2-4*r)/3),
      min_eq_left (by linarith : 3*r-1 ≤ 1-r),
      max_eq_left (by linarith : 3*r-1 ≤ 0)]
    ring
  rw [min_eq_left (by linarith : 1 ≤ 3*r)]
  rcases le_or_gt r (1/2) with hb|hb
  · rw [min_eq_left (by linarith : (0:ℝ) ≤ -r+1),
      min_eq_left (by linarith : (0:ℝ) ≤ (2-4*r)/3),
      min_eq_left (by linarith : 3*r-1 ≤ 1-r),
      max_eq_right (by linarith : 0 ≤ 3*r-1)]
    ring
  rw [min_eq_right (by linarith : (2-4*r)/3 ≤ (0:ℝ)),
    min_eq_right (by linarith : 1-r ≤ 3*r-1)]
  rcases le_or_gt r 1 with hc|hc
  · rw [min_eq_left (by linarith : (0:ℝ) ≤ -r+1),
      max_eq_right (by linarith : 0 ≤ 1-r)]
    ring
  · rw [min_eq_right (by linarith : -r+1 ≤ (0:ℝ)),
      max_eq_left (by linarith : 1-r ≤ 0)]
    ring

theorem gain_max {r : ℝ} (hr : 0 ≤ r) :
    joint r - truncated r ≤ 1/36 ∧
    (joint r - truncated r = 1/36 ↔ r = 1/2) := by
  rw [gain_formula hr]
  simp only [max_def, min_def]
  split_ifs <;> constructor <;> first | linarith | (constructor <;> intro <;> linarith)

theorem gain_pos {r : ℝ} (hr : 0 ≤ r) :
    truncated r < joint r ↔ 1/3 < r ∧ r < 1 := by
  rw [← sub_pos, gain_formula hr, div_pos_iff_of_pos_right (by norm_num : (0:ℝ) < 18),
    lt_max_iff,lt_min_iff]
  constructor
  · rintro (h|⟨h,k⟩)
    · exact (lt_irrefl _ h).elim
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨h,k⟩
    exact Or.inr ⟨by linarith,by linarith⟩

theorem at_half :
    truncated (1/2) = -1/6 ∧ pairBound (1/2) = 0 ∧
    joint (1/2) = -5/36 ∧ joint (1/2) - truncated (1/2) = 1/36 := by
  norm_num [joint,truncated,trial,pairBound,min_def]

theorem actual_calls :
    joint 1 = -7/18 ∧ joint (7/6) = -17/36 ∧
    joint 1 = truncated 1 ∧ joint (7/6) = truncated (7/6) := by
  norm_num [joint,truncated,trial,min_def]

end
end Twelve.Paired
