import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
open ABCarmichael

namespace ABCarmichaelOmega

theorem p217c_upper_exponent (m : ℝ) (hm : 0 < m) (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ k : ℕ,
      m ≤ (k : ℝ) * Real.log (Real.log X) / Real.log X →
      (k : ℝ) * Real.log (Real.log X) / Real.log X ≤ 1 →
        ({n : ℕ | (n : ℝ) ≤ X ∧ k ≤ n.primeFactors.card}.ncard : ℝ) ≤
          X ^ (1 - (k : ℝ) * Real.log (Real.log X) / Real.log X + ε) := by
  sorry

end ABCarmichaelOmega
