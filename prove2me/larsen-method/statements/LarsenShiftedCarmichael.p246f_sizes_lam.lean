import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3

namespace LarsenShiftedCarmichael

theorem p246f_sizes_lam (ι : ℝ) (hι : 0 < ι) (hι' : ι ≤ 1 / 1000) (ℓ₀ n Hmax l₀ : ℕ)
    (hℓ₀ : 0 < ℓ₀) (hn : 200 ≤ n) :
    ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ (w : ℕ) (t x : ℝ),
      w = ⌊y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι))⌋₊ → t = y ^ w → x = t ^ (1 / (1 / 5 - 5 * ι)) →
      ∀ (lam L Cc : ℕ), y ^ (1 / 6 - 2 * ι) / (7 * Real.log y ^ 20) ≤ Real.log lam →
        Real.log lam ≤ Real.log 2 + 30 * y ^ (1 / 6 - 2 * ι) * Real.log y →
        Real.log (L : ℝ) ≤ y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι)) → 1 ≤ L →
        ((y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι)) / Real.log y ^ 21) / w) ^ w ≤ (Cc : ℝ) * (Real.log x * Real.log (Real.log x)) →
        2 ≤ lam ∧ ((lam * ℓ₀ : ℕ) : ℝ) * (2 + Real.log ((L * ℓ₀ : ℕ) : ℝ)) ≤ (lam : ℝ) ^ 2 ∧
        ⌈((lam ^ 10 : ℕ) : ℝ) / 2⌉₊ + lam ^ 2 ≤ lam ^ 10 ∧ l₀ ≤ lam ∧
        Real.log (L : ℝ) ≤ (lam : ℝ) / (4 * ℓ₀) ∧ lam ^ 10 ≤ Cc ∧ x ^ ((1 : ℝ) / 200) ≤ (Cc : ℝ) ∧
        Hmax ^ 2 * (lam ^ 10) ^ 4 < Cc ∧ n ≤ Cc ∧ x ≤ (Cc.choose n : ℝ) := by
  sorry

end LarsenShiftedCarmichael
