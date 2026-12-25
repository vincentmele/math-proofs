import Mathlib
import Definitions.Def_ArtinBV
import P2MRelease.Close
import Proofs.Sol_ArtinPrimitiveRoots_psi_bombieri_vinogradov

namespace ArtinPrimitiveRoots

open Finset Real

theorem psi_bombieri_vinogradov (A η : ℝ) (hA : 0 < A) (hη : 0 < η) :
    ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X → ∀ a : ℕ → ℕ, (∀ q, Nat.Coprime (a q) q) →
      ∑ q ∈ Icc 1 ⌊(X : ℝ) ^ (1 / 2 - η)⌋₊, |psiAP X q (a q) - X / q.totient|
        ≤ C * (X * log X ^ (-A)) := by
  p2m_close @P2MRelease.sol_ArtinPrimitiveRoots_psi_bombieri_vinogradov

end ArtinPrimitiveRoots
