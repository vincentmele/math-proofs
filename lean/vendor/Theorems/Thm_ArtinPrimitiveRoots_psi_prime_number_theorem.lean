import Mathlib
import P2MRelease.Close
import Proofs.Sol_ArtinPrimitiveRoots_psi_prime_number_theorem

namespace ArtinPrimitiveRoots

open Finset Real
open scoped ArithmeticFunction.vonMangoldt

theorem psi_prime_number_theorem (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X → |(∑ n ∈ Ioc 0 X, Λ n) - X| ≤ C * (X * log X ^ (-A)) := by
  p2m_close @P2MRelease.sol_ArtinPrimitiveRoots_psi_prime_number_theorem

end ArtinPrimitiveRoots
