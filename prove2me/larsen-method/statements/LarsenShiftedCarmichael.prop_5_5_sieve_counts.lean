import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem prop_5_5_sieve_counts :
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → ∀ a b : ℤ, (a = 1 ∨ a = -1) → InE b →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n₂ : ℕ in Filter.atTop, (n₂ : ℝ) ^ (1 - ε) ≤ (P2set a T n₂).card) ∧
      (∀ᶠ n₂ : ℕ in Filter.atTop, ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n₃ : ℕ in Filter.atTop, (n₃ : ℝ) ^ (1 - ε) ≤ (P3set a b T n₂ n₃).card) := by
  sorry

end LarsenShiftedCarmichael
