import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.List.Sort

/-!
A verified finite reduction for the consecutive cube-full problem.
The sorting function need only preserve membership, since the test itself checks order.
The certificate at the large cutoff is evaluated separately by native_decide.
-/
namespace Twelve

def CubeFull (n : ℕ) : Prop := ∀ p : ℕ, Nat.Prime p → p ∣ n → p^3 ∣ n

def FiniteCheck : Prop :=
  ∀ n : ℕ, 0 < n → n+1 ≤ 2^54 → CubeFull n → CubeFull (n+1) → False

theorem cubeFull_iff_orders {n : ℕ} (hn : 0 < n) :
    CubeFull n ↔ ∀ p : ℕ, Nat.Prime p → p ∣ n → 3 ≤ n.factorization p := by
  unfold CubeFull
  exact forall_congr' fun _ => forall_congr' fun hp =>
    forall_congr' fun _ => hp.pow_dvd_iff_le_factorization hn.ne'

private theorem split_exp {e : ℕ} (h : 3 ≤ e) :
    ∃ i j k : ℕ, e = i*3 + j*4 + k*5 := by
  by_cases h0 : e % 3 = 0
  · exact ⟨e/3, 0, 0, by omega⟩
  by_cases h1 : e % 3 = 1
  · exact ⟨e/3-1, 1, 0, by omega⟩
  exact ⟨e/3-1, 0, 1, by omega⟩

private theorem split_product (n : ℕ) (f : Finset ℕ)
    (h : ∀ p ∈ f, 3 ≤ n.factorization p) :
    ∃ u v w : ℕ, (∏ p ∈ f, p ^ n.factorization p) = u^3 * v^4 * w^5 := by
  induction f using Finset.induction_on with
  | empty => exact ⟨1,1,1,by simp⟩
  | @insert p f hp ih =>
    obtain ⟨i,j,k,he⟩ := split_exp (h p (Finset.mem_insert_self p f))
    obtain ⟨u,v,w,hu⟩ := ih (fun q hq => h q (Finset.mem_insert_of_mem hq))
    refine ⟨p^i*u, p^j*v, p^k*w, ?_⟩
    rw [Finset.prod_insert hp, hu, he, Nat.pow_add, Nat.pow_add, Nat.pow_mul, Nat.pow_mul,
        Nat.pow_mul, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow]
    ac_rfl

/-- No coprimality restrictions on the three parameters are needed. -/
theorem cubeFull_iff_repr {n : ℕ} (hn : 0 < n) :
    CubeFull n ↔ ∃ u v w : ℕ, n = u^3*v^4*w^5 := by
  constructor
  · intro h
    have L : ∀ p ∈ n.primeFactors, 3 ≤ n.factorization p :=
      fun p hp => (cubeFull_iff_orders hn).mp h p
        (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
    have prod := Nat.factorization_prod_pow_eq_self hn.ne'
    rw [Nat.prod_factorization_eq_prod_primeFactors] at prod
    obtain ⟨u,v,w,hf⟩ := split_product n n.primeFactors L
    exact ⟨u,v,w,prod.symm.trans hf⟩
  · rintro ⟨u,v,w,rfl⟩ p hp hd
    rcases hp.dvd_mul.mp hd with h | h
    · rcases hp.dvd_mul.mp h with h | h
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 3) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
          (dvd_trans (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 3)
            (Nat.pow_dvd_pow v (by decide : 3 ≤ 4))) _) _
    · exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 3)
          (Nat.pow_dvd_pow w (by decide : 3 ≤ 5))) _

/-- Collect the values b*t^d that do not exceed T, starting at t. -/
private def collect (d b T : ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, out => out
  | k+1, t, out =>
    let m := b*t^d
    if m ≤ T then collect d b T k (t+1) (m :: out) else out

private theorem collect_mono {d b T k t x : ℕ} {out : List ℕ} (hx : x ∈ out) :
    x ∈ collect d b T k t out := by
  induction k generalizing t out with
  | zero => exact hx
  | succ k ih =>
    simp only [collect]
    split
    · exact ih (List.mem_cons_of_mem _ hx)
    · exact hx

private theorem collect_incl {d b T k t x : ℕ} (out : List ℕ)
    (ht : t ≤ x) (hk : x < t+k) (hT : b*x^d ≤ T) :
    b*x^d ∈ collect d b T k t out := by
  induction k generalizing t out with
  | zero => omega
  | succ k ih =>
    have H : b*t^d ≤ T := (Nat.mul_le_mul_left b (Nat.pow_le_pow_left ht d)).trans hT
    simp only [collect, if_pos H]
    by_cases h : x = t
    · subst x
      exact collect_mono List.mem_cons_self
    · exact ih _ (by omega) (by omega)

private def powers (d b T : ℕ) : List ℕ := collect d b T T 1 []

private theorem mem_powers {d b T x : ℕ} (hd : d ≠ 0) (hb : 0 < b)
    (hx : 0 < x) (hT : b*x^d ≤ T) : b*x^d ∈ powers d b T := by
  have h := (Nat.le_self_pow hd x).trans ((Nat.le_mul_of_pos_left (x^d) hb).trans hT)
  exact collect_incl [] hx (by omega) hT

def candidates (T : ℕ) : List ℕ :=
  (powers 5 1 T).flatMap fun r =>
    (powers 4 r T).flatMap fun q => powers 3 q T

theorem mem_candidates {n T : ℕ} (hn : 0 < n) (hb : n ≤ T) (hc : CubeFull n) :
    n ∈ candidates T := by
  obtain ⟨u,v,w,hu⟩ := (cubeFull_iff_repr hn).mp hc
  rw [hu] at hn hb ⊢
  have pu : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  have pv : 0 < v := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  have pw : 0 < w := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  have eq : u^3*v^4*w^5 = 1*w^5*v^4*u^3 := by rw [one_mul]; ac_rfl
  rw [eq] at hb ⊢
  have bv := (Nat.le_mul_of_pos_right _ (pow_pos pu 3)).trans hb
  have bw := (Nat.le_mul_of_pos_right _ (pow_pos pv 4)).trans bv
  exact List.mem_flatMap.mpr ⟨_, mem_powers (by decide) Nat.one_pos pw bw,
    List.mem_flatMap.mpr ⟨_, mem_powers (by decide)
      (Nat.mul_pos Nat.one_pos (pow_pos pw 5)) pv bv,
        mem_powers (by decide) (Nat.mul_pos (Nat.mul_pos Nat.one_pos
          (pow_pos pw 5)) (pow_pos pv 4)) pu hb⟩⟩

private def walk (x : ℕ) : List ℕ → Bool
  | [] => true
  | y::ys => if x = y ∨ x+1 < y then walk y ys else false

private def gaps : List ℕ → Bool
  | [] => true
  | x::xs => walk x xs

private theorem gaps_ok {l : List ℕ} (h : gaps l = true) :
    l.Pairwise (fun x y => x = y ∨ x+1 < y) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      change walk x (y::ys) = true at h
      simp only [walk] at h
      split at h
      · rename_i he
        have hs := ih h
        refine List.pairwise_cons.mpr ⟨?_, hs⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact he
        · have := (List.pairwise_cons.mp hs).1 z hz
          omega
      · contradiction

def finiteCert (T : ℕ) : Bool :=
  gaps ((candidates T).mergeSort (fun x y => decide (x ≤ y)))

theorem no_pair_of_cert {T : ℕ} (h : finiteCert T = true)
    (n : ℕ) (hn : 0 < n) (hb : n+1 ≤ T) (hc : CubeFull n) (hd : CubeFull (n+1)) : False := by
  let l := (candidates T).mergeSort (fun x y => decide (x ≤ y))
  have h1 : n ∈ l := List.mem_mergeSort.mpr (mem_candidates hn (by omega) hc)
  have h2 : n+1 ∈ l := List.mem_mergeSort.mpr (mem_candidates (Nat.succ_pos n) hb hd)
  have ha : l.Pairwise (fun x y => x+1 ≠ y ∧ y+1 ≠ x) := by
    apply List.Pairwise.imp _ (gaps_ok h)
    intro x y hxy
    omega
  exact (ha.forall (fun _ _ hr => hr.symm) h1 h2 (by omega)).1 rfl

theorem finiteCheck_of_cert (h : finiteCert (2^54) = true) : FiniteCheck :=
  no_pair_of_cert h

end Twelve
