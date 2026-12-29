import Mathlib
import Definitions.Def_L2MinusVanishing

namespace L2MinusVanishing

theorem p245e_fl_param (κ α A₁ c₁ : ℝ) (hκ : 0 < κ) (hα : 0 < α) (hα1 : α ≤ 1) (hA₁ : 1 ≤ A₁)
    (hc₁ : 1 ≤ c₁) :
    ∃ u₀ : ℝ, 3 ≤ u₀ ∧ ∀ u : ℝ, u₀ ≤ u → ∃ k m : ℕ, 2 ≤ k ∧ Even m ∧ 0 < m ∧
      (m : ℝ) * (1 + 4 / 2 ^ k) ≤ α * u - α * u / (2 * Real.log u) ∧
      Real.exp 1 * (k * c₁) / m ≤ 1 / 2 ∧
      Real.exp 1 * (4 * Real.exp (A₁ * (k * c₁)) * (Real.exp 1 * (k * c₁) / m) ^ m) ≤
        Real.exp (-α * u * (Real.log u - Real.log (Real.log (3 * u)) - Real.log (κ / α) - 2)) ∧
      Real.exp (-α * u * (Real.log u - Real.log (Real.log (3 * u)) - Real.log (κ / α) - 2)) ≤ 1 := by
  sorry

end L2MinusVanishing
