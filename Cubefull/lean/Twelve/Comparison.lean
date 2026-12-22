import Twelve.Phi
import Twelve.Conjugates
import Twelve.Branches

namespace Twelve
open Finset Real

/-- Use the actual consecutive pair, oriented so that 3 does not divide b. -/
def Oriented (n a b : ℕ) : Prop :=
  ((a = n ∧ b = n+1) ∨ (a = n+1 ∧ b = n)) ∧ ¬3 ∣ b

theorem orient_exists (n : ℕ) : ∃ a b, Oriented n a b := by
  by_cases h : 3 ∣ n
  · exact ⟨n,n+1, Or.inl ⟨rfl,rfl⟩, by omega⟩
  · exact ⟨n+1,n, Or.inr ⟨rfl,rfl⟩, h⟩

def QuarticData (a b : ℕ) (u : Fin 4 → ℂ) : Prop :=
  Function.Injective (fun i => u i ^ 3) ∧
  (∀ i, Cover.Fibre (a:ℂ) (b:ℂ) (u i ^ 3)) ∧
  ∑ i, u i ^ 3 = ((a:ℂ)-b)*(8*(a+b:ℂ))

theorem pair_coeffs {n a b : ℕ} (h : Oriented n a b) :
    ((a:ℂ)-b)^2 = 1 ∧ 8*((a:ℂ)+b) = ((16*((n:ℝ)+1)-8:ℝ):ℂ) := by
  rcases h.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> push_cast <;> constructor <;> ring

end Twelve
