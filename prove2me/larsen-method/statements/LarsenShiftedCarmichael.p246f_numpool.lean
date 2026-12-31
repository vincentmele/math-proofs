import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3

namespace LarsenShiftedCarmichael

theorem p246f_numpool (ι : ℝ) (hι : 0 < ι) (hι' : ι ≤ 1 / 1000) (ℓ₀ H n : ℕ) (hℓ₀ : 0 < ℓ₀) (hn : n = 400) :
    ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ (w : ℕ) (t x : ℝ), w = ⌊y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι))⌋₊ → t = y ^ w → x = t ^ (1 / (1 / 5 - 5 * ι)) →
      ∀ (lam L k Cc Ac J' : ℕ), y ^ (1 / 6 - 2 * ι) / (7 * Real.log y ^ 20) ≤ Real.log lam →
      Real.log lam ≤ Real.log 2 + 30 * y ^ (1 / 6 - 2 * ι) * Real.log y →
      (Real.log ((L : ℕ) : ℝ) ≤ y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι))) → 1 ≤ L → 0 < k → (k : ℝ) ≤ x →
      ((y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι)) / Real.log y ^ 21) / w) ^ w ≤ (Cc : ℝ) * (Real.log x * Real.log (Real.log x)) →
      Real.log (Cc : ℝ) ≤ y → Ac ≤ H * lam ^ 10 → Ac ≤ Cc →
      lam ^ 20 ≤ J' → (J' : ℝ) ≤ ((Cc - Ac : ℕ) : ℝ) ^ ι →
      1 ≤ Real.log x ∧ 1 ≤ Real.log x * Real.log (Real.log x) ^ 3 ∧ n ≤ Cc ∧ (n : ℝ) / Real.log x + (Real.sqrt (Real.log (Real.log x)))⁻¹ ≤ 1 ∧
      2 ≤ lam ∧ ((lam * H * ℓ₀ : ℕ) : ℝ) * (2 + Real.log ((L * k * ℓ₀ : ℕ) : ℝ)) ≤ (lam : ℝ) ^ 2 ∧
      4 * (n : ℝ) * ((lam * H * ℓ₀ : ℕ) : ℝ) * (Real.log x * Real.log (Real.log x) ^ 3) ≤ (lam : ℝ) ^ 2 ∧
      16 * lam ^ 9 ≤ lam ^ 10 ∧
      Real.cos (1 / (2 * (lam : ℝ) ^ 2)) ^ (16 * lam ^ 9) ≤ Real.exp (-(lam : ℝ) ^ 5) ∧
      ((L * k * ℓ₀ : ℕ) : ℝ) * ((lam ^ 10).choose (16 * lam ^ 9) : ℝ) *
        (1 - 1 / Real.log x) ^ (lam ^ 10 - 16 * lam ^ 9) ≤ 1 / 4 ∧
      lam ^ 10 ≤ J' ∧ (1 / 2 + ι) * (J' : ℝ) ≤ ((Cc - Ac : ℕ) : ℝ) / 2 ∧
      Real.exp (-(lam : ℝ) ^ 5) + Real.cos (1 / (2 * (lam : ℝ) ^ 2)) ^ J' + 2 * Real.exp (-2 * ι ^ 2 * J') ≤
        ((L * k * ℓ₀ : ℕ) : ℝ)⁻¹ * (J' : ℝ)⁻¹ ^ (lam ^ 2 + 1) / 2 ∧
      (Ac : ℝ) * ((lam ^ 10 : ℕ) : ℝ) / Cc ≤ 1 / 4 := by
  sorry

end LarsenShiftedCarmichael
