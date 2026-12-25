import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
open Real Filter
open scoped Topology

namespace CarmichaelShort

theorem supply_lichtman :
    (∀ θ : ℝ, ABCarmichael.lichtmanExp < θ → SupplyOne θ) ∧
    ∃ A₀ X₁ : ℝ, 1 ≤ A₀ ∧ ∀ X : ℝ, X₁ ≤ X →
      X / (Real.log X) ^ A₀ ≤
        ({p : ℕ | p.Prime ∧ X / 2 < p ∧ (p : ℝ) ≤ X ∧
          ∀ q ∈ (p - 1).primeFactors, (q : ℝ) ≤ X ^ (0.29 : ℝ)}.ncard : ℝ) := by
  sorry

end CarmichaelShort
