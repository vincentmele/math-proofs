import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem lemma_7_2_jordan (ε : ℝ) (h₀ : 0 ≤ ε) (h₁ : ε ≤ 1) (u : ℝ) :
    ‖((1 - ε : ℝ) : ℂ) + (ε : ℂ) * ephase u‖ ≤ Real.exp (-(8 * ε * (1 - ε) * distNearestInt u ^ 2)) := by
  sorry

end LarsenShiftedCarmichael
