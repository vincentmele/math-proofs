import Mathlib
import Definitions.Def_ArtinBV
import P2MRelease.Close
import Proofs.Sol_ArtinPrimitiveRoots_psi_small_conductor_bound

namespace ArtinPrimitiveRoots

open Real

theorem psi_small_conductor_bound (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X → ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ log X ^ B →
      ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 → ‖psiChar χ X‖ ≤ C * (X * log X ^ (-A)) := by
  p2m_close @P2MRelease.sol_ArtinPrimitiveRoots_psi_small_conductor_bound

end ArtinPrimitiveRoots
