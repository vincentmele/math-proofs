import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_WilliamsVariants

namespace WilliamsVariants

theorem order_two_classification (n : ℕ) (hn : ShuniaWilliams.IsWilliamsNumber n) :
    (ShuniaWilliams.IsCarmichaelOfOrder 2 n ↔ ∀ p ∈ n.primeFactors, (p ^ 2 - 1) ∣ (n - p)) ∧
    (Even n.primeFactors.card → ¬ ShuniaWilliams.IsCarmichaelOfOrder 2 n) ∧
    (n % 8 = 3 ∨ n % 8 = 5 → ShuniaWilliams.IsCarmichaelOfOrder 2 n) := by
  sorry

end WilliamsVariants
