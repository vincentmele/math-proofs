import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3

namespace LarsenShiftedCarmichael

theorem p246f_sizes_y (ι : ℝ) (hι : 0 < ι) (hι' : ι ≤ 1 / 1000) (ℓ₀ n B₀ : ℕ) (c X₀ : ℝ)
    (hc : 0 < c) :
    ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ (w : ℕ) (t x : ℝ),
      w = ⌊y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι))⌋₊ → t = y ^ w → x = t ^ (1 / (1 / 5 - 5 * ι)) →
      16 ≤ y ∧ y ≤ x ∧ 8 ≤ x ∧ X₀ ≤ x ∧ (B₀ : ℝ) < x ∧ (ℓ₀ : ℝ) < y ^ ((1 : ℝ) / 6 - ι) ∧
      Real.sqrt y ≤ y / (2 ^ 6 * Real.log y ^ 10) ∧
      x + 1 < Real.sqrt y ^ w * (x / Real.log x ^ 3) ∧
      (((⌊y⌋₊ ^ w * ⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ x ^ (2 : ℝ)) ∧
      (∀ K₁c K₂c : ℝ, c * x / (Real.log x * Real.log (Real.log x)) ≤ K₁c →
        c * x / (Real.log x * Real.log (Real.log x)) ≤ K₂c →
        K₁c * (2 * x / Real.log x ^ 2 + (1 + 2 ^ ((2 * n + 1 : ℝ) / ι)) * ℓ₀ * x /
            (Real.log x * Real.log (Real.log x) ^ 2)) +
          K₂c * (2 * x / Real.log x ^ 2 + (1 + 2 ^ ((2 * n + 1 : ℝ) / ι)) * ℓ₀ * x /
            (Real.log x * Real.log (Real.log x) ^ 2)) < K₁c * K₂c) := by
  sorry

end LarsenShiftedCarmichael
