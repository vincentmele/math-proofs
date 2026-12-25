import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_WilliamsVariants
import P2MRelease.Close
import Proofs.Sol_WilliamsVariants_order_two_classification


namespace WilliamsVariants

theorem order_two_classification (n : ℕ) (hn : ShuniaWilliams.IsWilliamsNumber n) :
    (ShuniaWilliams.IsCarmichaelOfOrder 2 n ↔ ∀ p ∈ n.primeFactors, (p ^ 2 - 1) ∣ (n - p)) ∧
    (Even n.primeFactors.card → ¬ ShuniaWilliams.IsCarmichaelOfOrder 2 n) ∧
    (n % 8 = 3 ∨ n % 8 = 5 → ShuniaWilliams.IsCarmichaelOfOrder 2 n) := by
  p2m_close @P2MRelease.sol_WilliamsVariants_order_two_classification

end WilliamsVariants
