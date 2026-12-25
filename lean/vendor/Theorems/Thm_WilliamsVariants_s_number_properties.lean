import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_WilliamsVariants
import P2MRelease.Close
import Proofs.Sol_WilliamsVariants_s_number_properties


namespace WilliamsVariants

theorem s_number_properties (n : ℕ) (hn : IsSNumber n) :
    ShuniaWilliams.IsWilliamsNumber n ∧ ShuniaWilliams.IsCarmichael n ∧
    ShuniaWilliams.IsCarmichaelOfOrder 2 n ∧ Odd n.primeFactors.card ∧ IsQTwo n := by
  p2m_close @P2MRelease.sol_WilliamsVariants_s_number_properties

end WilliamsVariants
