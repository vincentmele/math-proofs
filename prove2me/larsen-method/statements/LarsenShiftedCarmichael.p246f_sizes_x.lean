import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3

namespace LarsenShiftedCarmichael

theorem p246f_sizes_x (ι : ℝ) (hι : 0 < ι) (hι' : ι ≤ 1 / 1000) (B₀ : ℕ) :
    ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ (w : ℕ) (t x : ℝ),
      w = ⌊y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι))⌋₊ → t = y ^ w → x = t ^ (1 / (1 / 5 - 5 * ι)) →
      1 ≤ w ∧ (B₀ : ℝ) < x ^ ι ∧ y < x ^ ι ∧ 1 < x ^ ι ∧
      Real.log x * Real.log (Real.log x) ^ 3 < x ^ ι ∧
      y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι)) / Real.log y ^ 20 * Real.log 2 ≤ y := by
  sorry

end LarsenShiftedCarmichael
