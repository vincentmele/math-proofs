import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3

namespace LarsenShiftedCarmichael

theorem p246f_sizes_j (ι : ℝ) (hι : 0 < ι) (hι' : ι ≤ 1 / 1000) :
    ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ (w : ℕ) (t x : ℝ),
      w = ⌊y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι))⌋₊ → t = y ^ w → x = t ^ (1 / (1 / 5 - 5 * ι)) →
      ∀ (lam Cc : ℕ), y ^ (1 / 6 - 2 * ι) / (7 * Real.log y ^ 20) ≤ Real.log lam →
        Real.log lam ≤ Real.log 2 + 30 * y ^ (1 / 6 - 2 * ι) * Real.log y →
        x ^ ((1 : ℝ) / 200) ≤ (Cc : ℝ) →
        ∃ j : ℕ, 1 ≤ j ∧ 4 * j ≤ (lam ^ 10) ^ 2 ∧ (((⌊y⌋₊ ^ w * ⌊x⌋₊ + 1) ^ (⌈((lam ^ 10 : ℕ) : ℝ) / 2⌉₊ + lam ^ 2) : ℕ) : ℝ) ^ 4 ≤ (x ^ ι / 2) ^ j ∧
          32 * ((j : ℝ) * Real.log x ^ 3 * ((j * ⌊1 / ι⌋₊ + 1 : ℕ) : ℝ) ^ ⌊1 / ι⌋₊) ^ j < (((⌊y⌋₊ ^ w * ⌊x⌋₊ + 1) ^ (⌈((lam ^ 10 : ℕ) : ℝ) / 2⌉₊ + lam ^ 2) : ℕ) : ℝ) ^ 2 ∧
          16 * (2 * (j : ℝ) * Real.log x ^ 3 * ((j * ⌊1 / ι⌋₊ + 1 : ℕ) : ℝ) ^ ⌊1 / ι⌋₊) ^ j <
            ((Cc : ℝ) / (lam ^ 10 : ℕ)) ^ ⌈((lam ^ 10 : ℕ) : ℝ) / 2⌉₊ := by
  sorry

end LarsenShiftedCarmichael
