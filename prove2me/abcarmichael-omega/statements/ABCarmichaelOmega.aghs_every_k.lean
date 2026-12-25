import Mathlib
import Definitions.Def_FCG_NumberTheory_Carmichael

namespace ABCarmichaelOmega

theorem aghs_every_k :
    ∀ k : ℕ, 3 ≤ k → k ≤ 19565220 → ∃ n : ℕ, IsCarmichael n ∧ n.primeFactors.card = k := by
  sorry

end ABCarmichaelOmega
