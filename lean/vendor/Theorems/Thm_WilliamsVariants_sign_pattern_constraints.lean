import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_WilliamsVariants
import P2MRelease.Close
import Proofs.Sol_WilliamsVariants_sign_pattern_constraints


namespace WilliamsVariants

theorem sign_pattern_constraints (n : ℕ) :
    (HasSignPattern 1 (-1) n ↔ ShuniaWilliams.IsWilliamsNumber n) ∧
    (HasSignPattern 1 1 n ↔ IsSuperCarmichael n) ∧
    (HasSignPattern (-1) 1 n →
      Odd n ∧ n % 12 = 1 ∧ Even n.primeFactors.card ∧ ∀ p ∈ n.primeFactors, p % 12 = 11) ∧
    (HasSignPattern (-1) (-1) n → Odd n ∧ n % 12 = 11) := by
  p2m_close @P2MRelease.sol_WilliamsVariants_sign_pattern_constraints

end WilliamsVariants
