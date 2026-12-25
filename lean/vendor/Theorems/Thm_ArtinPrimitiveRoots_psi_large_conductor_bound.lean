import Mathlib
import Definitions.Def_ArtinBV
import P2MRelease.Close
import Proofs.Sol_ArtinPrimitiveRoots_psi_large_conductor_bound

namespace ArtinPrimitiveRoots

open Finset Real

theorem psi_large_conductor_bound (A η : ℝ) (hA : 0 < A) (hη : 0 < η) :
    ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X → ∀ R : ℕ, 1 ≤ R → (R : ℝ) ≤ (X : ℝ) ^ (1 / 2 - η) →
      ∑ d ∈ Ioc R (2 * R), (1 / (d.totient : ℝ)) * ∑ χ ∈ primChars d, ‖psiChar χ X‖
        ≤ C * X * (log X ^ 4 / R + log X ^ (-A)) := by
  p2m_close @P2MRelease.sol_ArtinPrimitiveRoots_psi_large_conductor_bound

end ArtinPrimitiveRoots
