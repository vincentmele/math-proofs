import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelSq

namespace LarsenShiftedCarmichael

theorem p246j_sqmult_d (s : ℤ) (hs : Odd s) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ SquareMultiplier 1 (-3 * s ^ 2) (p₁ * p₂) := by
  sorry

end LarsenShiftedCarmichael
