import Twelve.Principle
namespace Twelve.Paper
def form (a b : ℕ) : Form := ⟨-((a:ℤ)-b)*(8*(a+b)),18,0,-27⟩
variable {K : Type} [Field K]
theorem form_eval (a b : ℕ) (x : K) :
    (form a b).eval x = Cover.quartic (a:K) b x := by
  unfold form Form.eval Cover.quartic
  push_cast
  ring
theorem form_slope (a b : ℕ) (x : K) :
    (form a b).slope x = Cover.slope (a:K) b x := by
  unfold form Form.slope Cover.slope
  push_cast
  ring
end Twelve.Paper
