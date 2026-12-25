import Mathlib
open Real Filter
open scoped Topology

namespace HigherCarmichael

theorem p210c_roots (ℓ : ℕ) (hℓ : ℓ.Prime) (f : Polynomial (ZMod ℓ)) (hf : f ≠ 0) (hd : f.natDegree ≤ 4)
    (S : Finset ℕ) (hS : ∀ p ∈ S, f.eval (p : ZMod ℓ) = 0) :
    (S.image (fun p => p % ℓ)).card ≤ 4 := by
  sorry

end HigherCarmichael
