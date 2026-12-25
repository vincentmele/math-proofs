import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_WilliamsVariants

namespace WilliamsVariants

theorem s_number_properties (n : ℕ) (hn : IsSNumber n) :
    ShuniaWilliams.IsWilliamsNumber n ∧ ShuniaWilliams.IsCarmichael n ∧
    ShuniaWilliams.IsCarmichaelOfOrder 2 n ∧ Odd n.primeFactors.card ∧ IsQTwo n := by
  sorry

end WilliamsVariants
