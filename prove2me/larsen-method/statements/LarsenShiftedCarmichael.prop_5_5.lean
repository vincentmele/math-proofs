import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem prop_5_5 :
    ∃ T₀ : ℕ,
      (∀ a b : ℤ, (a = 1 ∨ a = -1) → InE b → ∀ T : ℕ, T₀ ≤ T → HypothesisLS a b T →
        ∃ p₂ p₃ : ℕ, p₂.Prime ∧ p₃.Prime ∧ p₂ < p₃ ∧ AdmissibleMultiplier a b (p₂ * p₃)) ∧
      ((∀ a b : ℤ, (a = 1 ∨ a = -1) → InE b → ∃ T : ℕ, T₀ ≤ T ∧ HypothesisLS a b T) →
        ∀ a b : ℤ, (a = 1 ∨ a = -1) → Odd b → ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
          x ^ ((1 : ℝ) / 108 - ε) < ABCarmichael.countPrimeTo a b (2 * b) x) := by
  sorry

end LarsenShiftedCarmichael
