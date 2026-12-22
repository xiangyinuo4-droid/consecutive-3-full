import Twelve.Pointwise
import Twelve.Conclusion

/-! The spectral input is given mark by mark. Scalar contact and
the endpoints of the archimedean integrals are kept separate. -/
namespace Twelve.Paper
noncomputable section
open Real Finset

def bandTerm : ℝ :=
   2 * (xlog 1 - xlog (1/4) - xlog (3/4) - (3/4)*(eulerGamma + log (2*π)))
   + (xlog 2 - 2*xlog (5/4) + xlog (1/2))
   + (log 2 + log 3 / 3)

/-- Input from the cited research. A finite set of primes may be enlarged
to include bad reduction. At the new primes lower bounds must still be
proved. The archimedean heights use a common enumeration of embeddings.
Neither cube-fullness nor any particular prime support is assumed. -/
def PointwiseInput : Prop :=
  ∀ (f : Form) (u : Fin 4 → ℂ), Function.Injective (fun i => (u i)^3) →
    (∀ i, f.eval ((u i)^3) = 0) → (∀ i, u i ≠ 0) → Cover.AllNonreal u →
    ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p) →
      ∃ (t : Finset ℕ) (d : ∀ p : t, Places p.val f) (h : Marks → ℝ),
        s ⊆ t ∧ (∀ p ∈ t, Nat.Prime p) ∧ Cover.Averaged u h ∧
        ∀ i, 3 * ((∑ p : t, (d p).value i) - h i) ≤ bandTerm

theorem quartic_of_pointwise (P : PointwiseInput) : QuarticComparison := by
  intro f u iu hf hu hn s b pr H
  obtain ⟨t,d,h,st,pt,hav,hh⟩ := P f u iu hf hu hn s pr
  have low : 12 * (∑ p ∈ s, b p * log p) ≤ ∑ i, ∑ p : t, (d p).value i := by
    have eq : (∑ p : t, (if p.val ∈ s then b p.val else 0) * log p.val) =
        ∑ p ∈ s, b p * log p := by
      refine (Finset.sum_attach t (fun p => (if p ∈ s then b p else 0) * log p)).trans ?_
      simp only [ite_mul,zero_mul,← sum_filter]
      rw [show t.filter (· ∈ s) = s by ext k; simp only [mem_filter]; exact and_iff_right_of_imp (fun a => st a)]
    rw [← eq,mul_sum,sum_comm]
    exact sum_le_sum fun p _ => (d p).bound (pt _ p.property) (H _ (pt _ p.property))
  have high := sum_le_sum (s:=univ) (fun i _ => hh i)
  rw [← mul_sum,sum_sub_distrib,Cover.averaged_sum hav, sum_const,card_univ,
    nsmul_eq_mul,show Fintype.card Marks = 12 by simp [Marks]] at high
  have norm : bandTerm/3 = phiX := phi_endpoints
  norm_num only [Nat.cast_ofNat] at high
  linarith only [low,high,norm]

theorem reduction_pointwise (P : PointwiseInput) (cert : finiteCert (2^54) = true) :
    Target := reduction (quartic_of_pointwise P) cert

end
end Twelve.Paper
