import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_WilliamsVariants

namespace WilliamsVariants

theorem williams_basic (n : ℕ) :
    (Squarefree n → 1 < n → ¬ n.Prime →
      (∀ p ∈ n.primeFactors, (p - 1) ∣ (n - 1) ∧ (p + 1) ∣ (n + 1)) →
      ShuniaWilliams.IsWilliamsNumber n) ∧
    (ShuniaWilliams.IsWilliamsNumber n →
      ¬ 3 ∣ n ∧ ∀ p ∈ n.primeFactors, 5 ≤ p ∧ p % 12 = n % 12) := by
  sorry

end WilliamsVariants
