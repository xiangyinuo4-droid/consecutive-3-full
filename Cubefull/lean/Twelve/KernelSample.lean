import Twelve.Finite

/-!
A modest kernel-only test. The library's mergeSort is well-founded,
so first use its proved equality with structurally recursive insertionSort.
The full 2^54 run has a separate trust boundary in Twelve.NativeCheck.
-/
namespace Twelve

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem kernelCert18 : finiteCert (2^18) = true := by
  unfold finiteCert
  rw [List.mergeSort_eq_insertionSort]
  decide +kernel

theorem no_pair_le_pow18 :
    ∀ n : ℕ, 0 < n → n+1 ≤ 2^18 → CubeFull n → CubeFull (n+1) → False :=
  no_pair_of_cert kernelCert18

#print axioms kernelCert18
#print axioms no_pair_le_pow18

end Twelve
