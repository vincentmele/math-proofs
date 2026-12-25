import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_WilliamsVariants

namespace WilliamsVariants

theorem class_inclusions :
    (∀ w : ℕ, IsRigidOrderTwo w →
      IsSuperCarmichael w ∧ ShuniaWilliams.IsCarmichael w ∧ ShuniaWilliams.IsCarmichaelOfOrder 2 w ∧
        Odd w ∧ IsQTwo w) ∧
    (∀ N : ℕ, IsSuperCarmichael N → ShuniaWilliams.IsCarmichael N ∧ Odd N ∧ N % 12 = 1) ∧
    (∀ n : ℕ, ShuniaWilliams.IsWilliamsNumber n → IsQTwo n) ∧
    (∀ n : ℕ, ShuniaWilliams.IsCarmichaelOfOrder 2 n → IsQTwo n) ∧
    (∀ n : ℕ, IsQTwo n → Odd n ∧ ∀ p ∈ n.primeFactors, Nat.Coprime n (p ^ 2 - 1)) ∧
    (∀ n : ℕ, ShuniaWilliams.IsWilliamsNumber n → ¬ IsSuperCarmichael n) := by
  sorry

end WilliamsVariants
