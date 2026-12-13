import Std

/-!
连续 3-full 数对在 abc 假设下的有限性（供复核）

Lean 4.19.0，仅使用标准库。运行：lean EventualThreeFull.lean
主定理：ConsecutiveThreeFull.no_consecutive_three_full_eventually

ABC 是主定理的显式前提。取 k=4 得 ε=1/4 的界，再利用每个素因子
指数至少为 3 得到根基上界。主定理允许阈值以下存在例外。
-/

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
