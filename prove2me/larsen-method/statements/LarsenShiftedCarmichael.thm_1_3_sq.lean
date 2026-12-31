import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelSq

namespace LarsenShiftedCarmichael

theorem thm_1_3_sq (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : Odd b)
    (hP : ∃ P : ℕ, SquareMultiplier a b P) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x ^ ((1 : ℝ) / 108 - ε) < ABCarmichael.countPrimeTo a b (2 * b) x := by
  sorry

end LarsenShiftedCarmichael
