import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
open Real Filter
open scoped Topology

namespace CarmichaelShort

theorem short_intervals (hGRH : ABCarmichael.GRHStatement) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x ^ (1 / 2 - ε) ≤
        ({n : ℕ | IsCarmichael n ∧ x < n ∧
          (n : ℝ) ≤ x + x * Real.exp (-((1 / 2 - ε) * Real.log x / Real.log (Real.log x)))}.ncard : ℝ) := by
  sorry

end CarmichaelShort
