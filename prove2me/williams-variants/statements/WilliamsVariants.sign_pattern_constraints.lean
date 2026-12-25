import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_WilliamsVariants

namespace WilliamsVariants

theorem sign_pattern_constraints (n : ℕ) :
    (HasSignPattern 1 (-1) n ↔ ShuniaWilliams.IsWilliamsNumber n) ∧
    (HasSignPattern 1 1 n ↔ IsSuperCarmichael n) ∧
    (HasSignPattern (-1) 1 n →
      Odd n ∧ n % 12 = 1 ∧ Even n.primeFactors.card ∧ ∀ p ∈ n.primeFactors, p % 12 = 11) ∧
    (HasSignPattern (-1) (-1) n → Odd n ∧ n % 12 = 11) := by
  sorry

end WilliamsVariants
