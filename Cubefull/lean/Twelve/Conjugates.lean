import Twelve.Radicals

/-! Permutation-invariance of the Archimedean average.
    The data record how the finitely many complex embeddings enumerate
    the fibre and act on the primitive cube root of unity. -/

namespace Twelve.Cover

def Averaged (u : Fin 4 → ℂ) (h : Fin 4 × Fin 3 → ℝ) : Prop :=
  ∃ (k : ℕ) (ξ : Fin k → ℂ) (perm : Fin k → Equiv.Perm (Fin 4 × Fin 3)),
    0 < k ∧ (∀ j, (ξ j)^3 = 1 ∧ ξ j ≠ 1) ∧
      ∀ i, h i = (∑ j, archMark (ξ j) (branches (ξ j) u (perm j i))) / (k:ℝ)

theorem averaged_sum {u : Fin 4 → ℂ} {h : Fin 4 × Fin 3 → ℝ} (havg : Averaged u h) :
    ∑ i, h i = 12 * archMean u := by
  obtain ⟨k,ξ,perm,hk,hξ,hh⟩ := havg
  have row (j : Fin k) :
      (∑ i, archMark (ξ j) (branches (ξ j) u (perm j i))) = 12 * archMean u := by
    have eq := Equiv.sum_comp (perm j) (fun i => archMark (ξ j) (branches (ξ j) u i))
    exact eq.trans (by linarith only [mean_of_twelve (hξ j).1 (hξ j).2 u])
  simp only [hh, div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [row, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn : (k:ℝ) ≠ 0 := by positivity
  field_simp

def AllNonreal (u : Fin 4 → ℂ) : Prop :=
  ∀ ζ : ℂ, ζ^3 = 1 → ζ ≠ 1 → ∀ k, 1-branches ζ u k ≠ 0 ∧
    ¬∃ r : ℝ, ζ - ζ^2*branches ζ u k = r*(1-branches ζ u k)

theorem all_nonreal {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hs : (a-b)^2=1)
    (hw : a+b ≠ 0) (hb8 : 8 < ‖b‖) (u : Fin 4 → ℂ)
    (hi : Function.Injective (fun i => (u i)^3))
    (hf : ∀ i, Fibre a b ((u i)^3)) : AllNonreal u := by
  intro ζ hz hn
  exact (all_marks ha hb hs hw hb8 hz hn u hi hf).2.2.1

end Twelve.Cover
