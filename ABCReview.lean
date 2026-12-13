import Mathlib.Data.Nat.Factorization.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Standalone review of ABC equivalence and eventual exclusion for
Erdős 364, 366 and the two-cubefull variant. Lean / Mathlib 4.19.0.
The three applications take StandardABC as an explicit hypothesis. -/

namespace ConsecutiveThreeFull

/-- 每对 (p,e) 表示一个素数底数和它的正指数。 -/
abbrev Factors := List (Nat × Nat)

def value : Factors → Nat
  | [] => 1
  | (p,e) :: rest => p^e * value rest

def radical : Factors → Nat
  | [] => 1
  | (p,_) :: rest => p * radical rest

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def FactorsOf (m : Nat) (f : Factors) : Prop :=
  value f = m ∧ (f.map Prod.fst).Nodup ∧
    ∀ pe ∈ f, IsPrime pe.1 ∧ 0 < pe.2

/-- 正整数 m 是 3-full 数，当且仅当对每个整除 m 的素数 p 都有 p³ ∣ m。
    以下用标准素因数分解表述：每个出现的素数的指数至少为 3。
    1 的分解是空列表，因而也满足条件。例：432 = 2⁴·3³ 满足，72 = 2³·3² 不满足。 -/
def ThreeFull (m : Nat) : Prop :=
  ∃ f : Factors, FactorsOf m f ∧ ∀ pe ∈ f, 3 ≤ pe.2

def Candidate (n : Nat) : Prop :=
  0 < n ∧ ThreeFull n ∧ ThreeFull (n+1)

/-- 同一个 K 必须适用于所有正整数 n。 -/
def ABCQuarter : Prop :=
  ∃ K : Nat, ∀ n : Nat, 0 < n → ∀ f g : Factors,
    FactorsOf n f → FactorsOf (n+1) g →
    (n+1)^4 ≤ K^4 * (radical f * radical g)^5

/-- 通常 abc 形式的整数指数版本。对每个 k ≥ 1 选择一个统一的 K；
    a,b 为互素正整数，c=a+b，三个分解的根基乘积即 rad(abc)。
    此处的 k 对应通常陈述中的 ε=1/k。 -/
def ABC : Prop :=
  ∀ k : Nat, 0 < k → ∃ K : Nat, ∀ a b : Nat,
    0 < a → 0 < b → Nat.gcd a b = 1 → ∀ fa fb fc : Factors,
    FactorsOf a fa → FactorsOf b fb → FactorsOf (a+b) fc →
    (a+b)^k ≤ K^k * (radical fa * radical fb * radical fc)^(k+1)

/-- 在 abc 中代入 k=4、a=n、b=1，得到相邻整数所需的特例。 -/
theorem abcQuarter_of_abc (h : ABC) : ABCQuarter := by
  obtain ⟨K, hK⟩ := h 4 (by decide)
  refine ⟨K, ?_⟩
  intro n hn f g hf hg
  have h_one : FactorsOf 1 [] := by simp [FactorsOf, value]
  have h_est := hK n 1 hn (by decide) (by simp) f [] g hf h_one hg
  simpa [radical] using h_est

/-- 从四次方形式的 abc 界和根基的三次方界推出明确上界。 -/
theorem bound_from_abc_estimate {n r K : Nat}
    (habc : (n + 1)^4 ≤ K^4 * r^5)
    (hrad : r^3 ≤ n * (n + 1)) : n + 1 < K^6 := by
  let c := n + 1
  have hc : n * c < c^2 := by
    simpa only [c, Nat.pow_succ, Nat.pow_zero, Nat.one_mul] using
      (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self n) (Nat.zero_lt_succ n))
  have hr : r^3 < c^2 := Nat.lt_of_le_of_lt hrad hc
  have hK : 0 < K := by
    cases K with
    | zero =>
      have hle : (n + 1)^4 ≤ 0 := by
        rw [Nat.zero_pow (by decide), Nat.zero_mul] at habc
        exact habc
      exact False.elim (Nat.not_le_of_lt (Nat.pow_pos (Nat.zero_lt_succ n)) hle)
    | succ k => exact Nat.zero_lt_succ k
  have hp : 0 < K ^ 12 := Nat.pow_pos hK
  have h :
      c^2 * c^10 < (K^6)^2 * c^10 := calc
    c^2 * c^10 = (c^4)^3 := by rw [← Nat.pow_add, ← Nat.pow_mul]
    _ ≤ (K^4 * r^5)^3 := Nat.pow_le_pow_left habc 3
    _ = K^12 * (r^3)^5 := by rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul]
    _ < K^12 * (c^2)^5 :=
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hr (by decide)) hp
    _ = (K^6)^2 * c^10 := by rw [← Nat.pow_mul, ← Nat.pow_mul]
  have hs := Nat.lt_of_mul_lt_mul_right h
  exact Nat.lt_of_not_ge (fun hle => Nat.not_le_of_lt hs (Nat.pow_le_pow_left hle 2))

private theorem radical_cube_le {f : Factors}
    (hp : ∀ pe ∈ f, IsPrime pe.1) (he : ∀ pe ∈ f, 3 ≤ pe.2) :
    (radical f)^3 ≤ value f := by
  induction f with
  | nil => decide
  | cons pe rest ih =>
    obtain ⟨p,e⟩ := pe
    have hprime := (hp (p,e) (List.mem_cons_self ..)).1
    have hexp := he (p,e) (List.mem_cons_self ..)
    have hp_pos : 0 < p := Nat.lt_of_lt_of_le (by decide : 0 < 2) hprime
    have head : p^3 ≤ p^e := Nat.pow_le_pow_right hp_pos hexp
    have tail := ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
      (fun q hq => he q (List.mem_cons_of_mem _ hq))
    simpa only [radical, value, Nat.mul_pow] using Nat.mul_le_mul head tail

theorem candidates_bounded (h : ABCQuarter) :
    ∃ K : Nat, ∀ n, Candidate n → n + 1 < K^6 := by
  obtain ⟨K, hK⟩ := h
  refine ⟨K, ?_⟩
  intro n hn
  obtain ⟨hnpos, ⟨f, hf, ef⟩, ⟨g, hg, eg⟩⟩ := hn
  have rf := radical_cube_le (fun pe hpe => (hf.2.2 pe hpe).1) ef
  have rg := radical_cube_le (fun pe hpe => (hg.2.2 pe hpe).1) eg
  rw [hf.1] at rf
  rw [hg.1] at rg
  apply bound_from_abc_estimate (hK n hnpos f g hf hg)
  rw [Nat.mul_pow]
  exact Nat.mul_le_mul rf rg

/-- 假设 abc，则对所有充分大的 n，n 与 n+1 至少有一项不是 3-full。 -/
theorem no_consecutive_three_full_eventually (habc : ABC) :
    ∃ N : Nat, 0 < N ∧ ∀ n : Nat, N ≤ n →
      ¬ (ThreeFull n ∧ ThreeFull (n + 1)) := by
  obtain ⟨K, bound⟩ := candidates_bounded (abcQuarter_of_abc habc)
  refine ⟨K^6 + 1, Nat.zero_lt_succ _, ?_⟩
  intro n hn hpair
  have hn_pos : 0 < n := by omega
  have hb := bound n ⟨hn_pos, hpair⟩
  omega

end ConsecutiveThreeFull

namespace ConsecutiveThreeFull

def rad (n : ℕ) := n.primeFactors.prod id

private theorem supports (f : Factors)
    (hf : ∀ pe ∈ f, IsPrime pe.1 ∧ 0 < pe.2) :
    0 < value f ∧ (value f).primeFactors = (f.map Prod.fst).toFinset := by
  induction f with
  | nil => simp [value]
  | cons pe l ih =>
    obtain ⟨p,e⟩ := pe
    obtain ⟨hp,he⟩ := hf (p,e) (by simp)
    have h : Nat.Prime p := Nat.prime_def.mpr hp
    have he' : 0 < e := he
    obtain ⟨hv,hs⟩ := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))
    refine ⟨Nat.mul_pos (pow_pos h.pos e) hv, ?_⟩
    rw [value, Nat.primeFactors_mul (pow_pos h.pos e).ne' hv.ne',
      Nat.primeFactors_pow _ he'.ne', h.primeFactors, hs]
    ext; simp

theorem rad_eq {n : ℕ} {f : Factors} (hf : FactorsOf n f) : rad n = radical f := by
  unfold rad
  rw [← hf.1, (supports f hf.2.2).2, List.prod_toFinset id hf.2.1]
  clear hf
  induction f with
  | nil => rfl
  | cons p l ih => simp only [List.map_cons, List.prod_cons, id_eq, radical, ih]

theorem factors_exist {n : ℕ} (hn : 0 < n) : ∃ f, FactorsOf n f := by
  let g := fun p => (p,n.factorization p)
  refine ⟨n.primeFactors.toList.map g, ?_, ?_, ?_⟩
  · have h (l : List ℕ) : value (l.map g) = (l.map fun p => p ^ n.factorization p).prod := by
      induction l with
      | nil => rfl
      | cons p l ih => simp only [List.map_cons, List.prod_cons, value, ih, g]
    rw [h, ← List.prod_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset]
    exact Nat.factorization_prod_pow_eq_self hn.ne'
  · simpa [List.map_map, g, Function.comp_def] using n.primeFactors.nodup_toList
  · intro pe h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    have hm := Finset.mem_toList.mp hp
    exact ⟨Nat.prime_def.mp (Nat.prime_of_mem_primeFactors hm),
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (show p ∈ n.factorization.support from hm))⟩

theorem rad_mul {a b : ℕ} (h : a.Coprime b) : rad (a*b) = rad a * rad b := by
  unfold rad
  rw [h.primeFactors_mul, Finset.prod_union h.disjoint_primeFactors]

def IntegerABC : Prop :=
  ∀ k : ℕ, 0 < k → ∃ K : ℕ, ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
    (a+b)^k ≤ K^k * rad (a*b*(a+b))^(k+1)

theorem abc_iff_integer : ABC ↔ IntegerABC := by
  have eq {a b : ℕ} (h : a.Coprime b) :
      rad (a*b*(a+b)) = rad a * rad b * rad (a+b) := by
    rw [rad_mul (Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_self_add_right.mpr h,
      (Nat.coprime_add_self_right.mpr h.symm)⟩), rad_mul h]
  constructor
  · intro h k hk
    obtain ⟨K,hK⟩ := h k hk
    refine ⟨K, fun a b ha hb hab => ?_⟩
    obtain ⟨f,hf⟩ := factors_exist ha
    obtain ⟨g,hg⟩ := factors_exist hb
    obtain ⟨l,hl⟩ := factors_exist (Nat.add_pos_left ha b)
    rw [eq hab, rad_eq hf, rad_eq hg, rad_eq hl]
    exact hK a b ha hb hab f g l hf hg hl
  · intro h k hk
    obtain ⟨K,hK⟩ := h k hk
    refine ⟨K, fun a b ha hb hab f g l hf hg hl => ?_⟩
    rw [← rad_eq hf, ← rad_eq hg, ← rad_eq hl, ← eq hab]
    exact hK a b ha hb hab

end ConsecutiveThreeFull

namespace ConsecutiveThreeFull

/-- For positive m, rad(m)^k divides m iff every prime exponent is at least k. -/
def Full (k m : ℕ) : Prop := 0 < m ∧ rad m ^ k ∣ m

theorem full_iff {m k : ℕ} (hm : 0 < m) :
    Full k m ↔ ∀ p : ℕ, p.Prime → p ∣ m → p^k ∣ m := by
  constructor
  · intro h p hp hd
    have hmem := Nat.mem_primeFactors.mpr ⟨hp, hd, hm.ne'⟩
    exact dvd_trans (pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem id hmem) k) h.2
  · intro h
    refine ⟨hm, ?_⟩
    unfold rad
    rw [← Finset.prod_pow]
    have he : (∏ p ∈ m.primeFactors, p ^ m.factorization p) = m :=
      Nat.factorization_prod_pow_eq_self hm.ne'
    refine dvd_trans (Finset.prod_dvd_prod_of_dvd _ _ ?_) (dvd_of_eq he)
    intro p hp
    obtain ⟨hprime,hdiv,hne⟩ := Nat.mem_primeFactors.mp hp
    exact pow_dvd_pow p ((hprime.pow_dvd_iff_le_factorization hne).mp (h p hprime hdiv))

theorem mixed_bound {a c : ℕ} (ha : Full 2 a) (hc : Full 3 c) (h : a+1=c) :
    rad (a*c)^6 < c^5 := by
  have hp : a.Coprime c := h ▸ Nat.coprime_self_add_right.mpr (Nat.coprime_one_right a)
  rw [rad_mul hp, Nat.mul_pow]
  calc
    _ = (rad a ^ 2)^3 * (rad c ^ 3)^2 := by rw [← pow_mul, ← pow_mul]
    _ ≤ a^3 * c^2 := Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_of_dvd ha.1 ha.2) _)
      (Nat.pow_le_pow_left (Nat.le_of_dvd hc.1 hc.2) _)
    _ < c^3 * c^2 := Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_left (by omega) (by decide)) (pow_pos hc.1 _)
    _ = c^5 := (pow_add c 3 2).symm

theorem mixed_eventually (h : ABC) :
    ∃ N : ℕ, 0 < N ∧ ∀ a ≥ N, ¬ (Full 2 a ∧ Full 3 (a+1)) := by
  obtain ⟨K,hK⟩ := abc_iff_integer.mp h 11 (by decide)
  refine ⟨K^11+1, Nat.succ_pos _, ?_⟩
  intro a ha pair
  let c := a+1
  have hc : 0 < c := Nat.succ_pos _
  have b := hK a 1 pair.1.1 (by decide) (Nat.coprime_one_right a)
  rw [Nat.mul_one] at b
  have r := mixed_bound pair.1 pair.2 rfl
  have hle : c * c^10 ≤ K^11 * c^10 := calc
    c * c^10 = c^11 := by rw [pow_succ c 10, Nat.mul_comm]
    _ ≤ K^11 * rad (a*c)^12 := b
    _ ≤ K^11 * (c^5)^2 := by
      rw [show 12 = 6 * 2 by decide, pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left r.le _)
    _ = K^11 * c^10 := by rw [← pow_mul]
  exact Nat.not_lt_of_ge hle (Nat.mul_lt_mul_of_pos_right
    (show K^11 < c from Nat.lt_trans ha (Nat.lt_succ_self a)) (pow_pos hc _))

theorem double_eventually (h : ABC) :
    ∃ N : ℕ, 0 < N ∧ ∀ a ≥ N, ¬ (Full 3 a ∧ Full 3 (a+1)) := by
  obtain ⟨N,hN,b⟩ := mixed_eventually h
  exact ⟨N,hN,fun a ha p => b a ha ⟨⟨p.1.1, dvd_trans
    (pow_dvd_pow (rad a) (by decide : 2 ≤ 3)) p.1.2⟩,p.2⟩⟩

theorem triple_reduction {n : ℕ} (a : Full 2 n) (b : Full 2 (n+1)) (d : Full 2 (n+2)) :
    Full 2 (n*(n+2)) ∧ Full 3 (n*(n+2)+1) := by
  have eq : n*(n+2)+1 = (n+1)^2 := by
    rw [Nat.pow_two, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_add,
      Nat.mul_one, Nat.mul_succ n 1, Nat.mul_one]
    omega
  rw [eq]
  have hr : rad (n*(n+2)) ∣ rad n * rad (n+2) := by
    unfold rad
    rw [Nat.primeFactors_mul a.1.ne' d.1.ne']
    exact ⟨_, (Finset.prod_union_inter (s₁ := n.primeFactors)
      (s₂ := (n+2).primeFactors) (f := id)).symm⟩
  refine ⟨⟨Nat.mul_pos a.1 d.1, dvd_trans (pow_dvd_pow_of_dvd hr 2) ?_⟩,
    pow_pos b.1 _, ?_⟩
  · rw [mul_pow]
    exact mul_dvd_mul a.2 d.2
  · unfold rad
    rw [Nat.primeFactors_pow _ (by decide : 2 ≠ 0)]
    have h4 := pow_dvd_pow_of_dvd b.2 2
    rw [← pow_mul] at h4
    exact dvd_trans (pow_dvd_pow _ (by decide : 3 ≤ 2*2)) h4

theorem triple_eventually (h : ABC) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, ¬ (Full 2 n ∧ Full 2 (n+1) ∧ Full 2 (n+2)) := by
  obtain ⟨N,hN,b⟩ := mixed_eventually h
  exact ⟨N,hN,fun n hn p => b _ (hn.trans (Nat.le_mul_of_pos_right n (Nat.succ_pos _)))
    (triple_reduction p.1 p.2.1 p.2.2)⟩

end ConsecutiveThreeFull

namespace ConsecutiveThreeFull

/-- The usual real-exponent abc statement with a positive uniform multiplier. -/
def StandardABC : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ a b c : ℕ,
    0 < a → 0 < b → 0 < c → a+b=c → Nat.Coprime a b →
    (c : ℝ) ≤ C * (↑((a*b*c).primeFactors.prod id) : ℝ) ^ (1+ε)

private theorem power_step (c R K k : ℕ) (hk : 0 < k) :
    c^k ≤ K^k * R^(k+1) ↔
    (c : ℝ) ≤ (K : ℝ) * (R : ℝ) ^ (1 + 1/(k : ℝ)) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have he : (1 + 1/(k : ℝ)) * k = ((k+1 : ℕ) : ℝ) := by
    rw [add_mul, one_mul, div_mul_cancel₀ _ hk'.ne', Nat.cast_add, Nat.cast_one]
  have hr : (0:ℝ) ≤ R := Nat.cast_nonneg R
  have hm := mul_nonneg (Nat.cast_nonneg (α := ℝ) K)
    (Real.rpow_nonneg hr (1+1/(k:ℝ)))
  rw [← pow_le_pow_iff_left₀ (Nat.cast_nonneg c) hm hk.ne', mul_pow,
    ← Real.rpow_mul_natCast hr, he, Real.rpow_natCast]
  norm_cast

theorem abc_iff_standard : ABC ↔ StandardABC := by
  rw [abc_iff_integer]
  constructor
  · intro h ε hε
    obtain ⟨m,hm⟩ := exists_nat_one_div_lt hε
    let k := m+1
    have hk : 0 < k := Nat.succ_pos _
    have hε' : 1/(k:ℝ) ≤ ε := by simpa [k] using hm.le
    obtain ⟨K,hK⟩ := h k hk
    refine ⟨↑(K+1 : ℕ), by exact_mod_cast Nat.succ_pos K, ?_⟩
    intro a b c ha hb hc hab hcop
    subst c
    let R := rad (a*b*(a+b))
    have hR : 1 ≤ R := Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd (a*b*(a+b)))
      (Nat.mul_pos (Nat.mul_pos ha hb) (Nat.add_pos_left ha b))
    have hr : (1:ℝ) ≤ R := by exact_mod_cast hR
    have h1 := (power_step _ R K k hk).mp (hK a b ha hb hcop)
    exact h1.trans (mul_le_mul (by exact_mod_cast Nat.le_succ K)
      (Real.rpow_le_rpow_of_exponent_le hr (add_le_add_left hε' 1))
      (Real.rpow_nonneg (Nat.cast_nonneg R) _) (Nat.cast_nonneg _))
  · intro h k hk
    have hk' : (0:ℝ) < k := by exact_mod_cast hk
    obtain ⟨C,_,hC⟩ := h (1/(k:ℝ)) (one_div_pos.mpr hk')
    obtain ⟨K,hK⟩ := exists_nat_ge C
    refine ⟨K, fun a b ha hb hcop => (power_step _ _ K k hk).mpr ?_⟩
    exact (hC a b (a+b) ha hb (Nat.add_pos_left ha b) rfl hcop).trans
      (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (Nat.cast_nonneg _) _))

example : StandardABC ↔ ABC := abc_iff_standard.symm

theorem erdos366 (h : StandardABC) :
    ∃ N : ℕ, 0 < N ∧ ∀ a ≥ N, ¬ (Full 2 a ∧ Full 3 (a+1)) := mixed_eventually (abc_iff_standard.mpr h)
theorem erdos364 (h : StandardABC) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, ¬ (Full 2 n ∧ Full 2 (n+1) ∧ Full 2 (n+2)) := triple_eventually (abc_iff_standard.mpr h)
theorem erdos366_weaker (h : StandardABC) :
    ∃ N : ℕ, 0 < N ∧ ∀ a ≥ N, ¬ (Full 3 a ∧ Full 3 (a+1)) := double_eventually (abc_iff_standard.mpr h)

end ConsecutiveThreeFull

#print axioms ConsecutiveThreeFull.abc_iff_standard

#print axioms ConsecutiveThreeFull.erdos364

#print axioms ConsecutiveThreeFull.erdos366

#print axioms ConsecutiveThreeFull.erdos366_weaker
