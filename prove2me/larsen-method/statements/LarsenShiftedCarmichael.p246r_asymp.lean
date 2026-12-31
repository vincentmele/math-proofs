import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246r_asymp (ι ρ C : ℝ) (κ : ℕ) (hι : 0 < ι) (hι' : ι ≤ 1 / 100) (hρ : 0 < ρ)
    (hρ' : ρ ≤ 1 / 18 - 3 * ι) (hC : 0 < C) (hκ : 20 ≤ κ) :
    ∀ᶠ y : ℝ in Filter.atTop, 1 ≤ y ∧ 2 ≤ Real.log y ∧ 5120 ≤ Real.log y ∧
      y ^ (ρ - (1 / 6 - 2 * ι)) * Real.log y ^ 3 ≤ 40 * C * Real.log y ^ κ ∧
      64 * (1 + Real.log y) * Real.log y ^ 3 ≤ 40 * C * Real.log y ^ κ ∧
      7 * (⌈2 * Real.log y⌉₊ : ℝ) + (7 * (⌈2 * Real.log y⌉₊ : ℝ)) ^ 6 * (1 + Real.log y) * y ^ ρ *
        Real.log y ^ 3 / (40 * C * Real.log y ^ κ) ≤ Real.exp (-1) * y ^ ρ ∧
      (y + 1) * Real.exp (-(⌈2 * Real.log y⌉₊ : ℝ)) ≤ 1 / 6 ∧
      16 * (y ^ ρ) ^ 2 * Real.log y ^ 6 *
        (y ^ (ρ - (1 / 6 - 2 * ι)) * Real.log y ^ 3 / (40 * C * Real.log y ^ κ)) ≤ C ^ 2 / 2880 ∧
      16 * (y ^ ρ) ^ 2 ≤ C * y / Real.log y ^ 3 ∧
      (y + 1) ^ ⌊y ^ ρ⌋₊ * y ^ ⌊y ^ ρ⌋₊ * (y + 1) *
        Real.exp (-(y ^ (1 / 6 - 2 * ι) / (16 * y ^ ρ * Real.log y ^ (κ + 7)))) ≤ 1 / 6 ∧
      7680 * Real.pi ^ 2 * (Real.logb 4 (16 * Real.pi ^ 2 * y ^ ρ) + 1) ^ 2 ≤ Real.log y ^ 3 ∧
      Real.log y ^ 7 * y ^ ρ ≤ 5 * y ^ 2 ∧
      ∑ p ∈ (Finset.range (⌊y⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ y ^ ((1 : ℝ) / 7) < (p : ℝ)),
        (1 : ℝ) / p ≤ 5 / 2 ∧
      1 + y ^ ((1 : ℝ) / 2) ≤ C * y / Real.log y ^ 3 ∧
      2 * ((y + 1) ^ ⌊y ^ ρ⌋₊ * y ^ ⌊y ^ ρ⌋₊ * (y + 1) + 1) *
        Real.exp (-(y ^ (1 / 6 - 2 * ι) / (3072 * y ^ ρ * Real.log y ^ (κ + 8)))) < 1 ∧
      512 * Real.log y ^ (κ + 8) ≤ y ^ (2 * ι) ∧
      2 * Real.log y ^ κ ≤ y ^ (1 / 6 - 2 * ι + ρ) := by
  sorry

end LarsenShiftedCarmichael
