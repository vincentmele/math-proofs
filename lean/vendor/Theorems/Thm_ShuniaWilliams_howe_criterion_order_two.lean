import Mathlib
import Definitions.Def_ShuniaWilliams
import P2MRelease.Close
import Proofs.Sol_ShuniaWilliams_howe_criterion_order_two

namespace ShuniaWilliams
theorem howe_criterion_order_two (n : ℕ) (hn : 1 < n) (hnc : ¬ n.Prime) :
    IsCarmichaelOfOrder 2 n ↔
      Squarefree n ∧
        ∀ p ∈ n.primeFactors, ∀ r : ℕ, 1 ≤ r → r ≤ 2 →
          ∃ i : ℕ, n % (p ^ r - 1) = p ^ i % (p ^ r - 1) := by
  p2m_close @P2MRelease.sol_ShuniaWilliams_howe_criterion_order_two
end ShuniaWilliams
