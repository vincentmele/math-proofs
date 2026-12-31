import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3

namespace LarsenShiftedCarmichael

theorem p246f_numfinal (ι : ℝ) (hι : 0 < ι) (hι' : ι ≤ 1 / 1000) (ℓ₀ H : ℕ) (hℓ₀ : 0 < ℓ₀) (hH : 1 ≤ H)
    (η : ℝ) (hη : 0 < η) :
    ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ (w : ℕ) (t x : ℝ), w = ⌊y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι))⌋₊ → t = y ^ w → x = t ^ (1 / (1 / 5 - 5 * ι)) →
      ∀ (lam L k₁ k₂ C₁ C₂ A₁ A₂ J' : ℕ), y ^ (1 / 6 - 2 * ι) / (7 * Real.log y ^ 20) ≤ Real.log lam →
      Real.log lam ≤ Real.log 2 + 30 * y ^ (1 / 6 - 2 * ι) * Real.log y →
      (Real.log ((L : ℕ) : ℝ) ≤ y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι))) → 1 ≤ L → 0 < k₁ → (k₁ : ℝ) ≤ x →
      ((y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι)) / Real.log y ^ 21) / w) ^ w ≤ (C₁ : ℝ) * (Real.log x * Real.log (Real.log x)) →
      Real.log (C₁ : ℝ) ≤ y → A₁ ≤ H * lam ^ 10 → A₁ ≤ C₁ →
      (Real.log ((L : ℕ) : ℝ) ≤ y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι))) → 1 ≤ L → 0 < k₂ → (k₂ : ℝ) ≤ x →
      ((y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι)) / Real.log y ^ 21) / w) ^ w ≤ (C₂ : ℝ) * (Real.log x * Real.log (Real.log x)) →
      Real.log (C₂ : ℝ) ≤ y → A₂ ≤ H * lam ^ 10 → A₂ ≤ C₂ →
      lam ^ 20 ≤ J' → (J' : ℝ) ≤ ((C₁ - A₁ : ℕ) : ℝ) ^ ι → (J' : ℝ) ≤ ((C₂ - A₂ : ℕ) : ℝ) ^ ι →
      (((⌊y⌋₊ ^ w * ⌊x⌋₊ + 1 : ℕ) : ℝ) ^ ((2 * H * (lam ^ 10 : ℕ) + (1 + 2 * ι) * J' : ℝ))) ^ ((1 - 2 * ι) / (1 + 2 * ι) * (1 - ι) * ((1 / 18 - 3 * ι) * (1 - ι) * (1 / 5 - 5 * ι) / (6 / 5 - 5 * ι)) - η) <
        (1 / 2 * (((C₁ - A₁).choose ⌈(1 / 2 - ι) * (J' : ℝ)⌉₊ : ℕ) : ℝ) * (((L * k₂ * ℓ₀ : ℕ) : ℝ)⁻¹ * (J' : ℝ)⁻¹ ^ (lam ^ 2 + 1) / 2)) *
        (1 / 2 * (((C₂ - A₂).choose ⌈(1 / 2 - ι) * (J' : ℝ)⌉₊ : ℕ) : ℝ) * (((L * k₁ * ℓ₀ : ℕ) : ℝ)⁻¹ * (J' : ℝ)⁻¹ ^ (lam ^ 2 + 1) / 2)) := by
  sorry

end LarsenShiftedCarmichael
