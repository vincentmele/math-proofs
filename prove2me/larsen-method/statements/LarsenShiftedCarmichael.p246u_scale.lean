import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246u_scale (ι δ ρ : ℝ) (hι : 0 < ι) (hι' : ι ≤ 1 / 100) (hδ : 4 * ι < δ) (hδ' : δ ≤ 1 / 5 - ι)
    (hρ : 0 < ρ) (hρ' : ρ < 1 / 6 - 2 * ι) (X₀ η C c : ℝ) (hη : 0 < η) (hc : 0 < c) (γ : ℝ)
    (hγ : 1 / 6 - 2 * ι + ι * ρ < γ) :
    ∃ y₁ : ℝ, 1 ≤ y₁ ∧ ∀ y : ℝ, y₁ ≤ y → ∀ (w : ℕ) (t x : ℝ),
      w = ⌊y ^ (1 / 6 - 2 * ι + ι * ρ)⌋₊ → t = y ^ w → x = t ^ (1 / (δ - 4 * ι)) →
      1 ≤ w ∧ (w : ℝ) ≤ y ^ ((1 : ℝ) / 4) ∧ X₀ ≤ x ∧ 1 < x ∧ Real.exp 1 ≤ Real.log x ∧
      Real.log x ≤ y ^ γ ∧ y ≤ x ^ (ι / 2) ∧ t = x ^ (δ - 4 * ι) ∧ Real.log x ≤ 2 ^ w ∧
      2 * Real.log (Real.log x) ≤ c * Real.log x ^ 2 ∧
      C * y ^ (1 / 6 - 2 * ι) * (2 / y ^ ((1 / 6 - 2 * ι) * (1 + ι))) ≤ η ∧
      2 ≤ y ^ ((1 / 6 - 2 * ι) * (1 + ι)) := by
  sorry

end LarsenShiftedCarmichael
