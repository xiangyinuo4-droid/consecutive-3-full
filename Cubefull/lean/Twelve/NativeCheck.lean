import Twelve.Finite

/-!
Optional compiler-trusting check. This file is isolated from the kernel-only reduction.
The theorem uses Lean.ofReduceBool via native_decide.
-/
namespace Twelve

theorem nativeCert54 : finiteCert (2^54) = true := by native_decide

theorem finiteCheck_native : FiniteCheck := finiteCheck_of_cert nativeCert54

#print axioms finiteCheck_native
end Twelve
