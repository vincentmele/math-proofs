import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf

namespace GP2aLowerHalf

theorem core_count (hGRH : ABCarmichael.GRHStatement) :
    ∃ C₁ X₀ : ℝ, 1 ≤ C₁ ∧ ∀ B τ ε Y : ℝ, 2 < B → 0 < τ → 0 < ε → ε < 1 / 2 →
      Admissible C₁ X₀ B τ ε Y → ∀ R : ℕ, Rminus B τ Y ≤ (R : ℝ) → (R : ℝ) ≤ Rplus τ Y →
        Y ^ ((1 - 1 / B - ε) * R) ≤ ((ABCarmichaelOmega.exactOmegaSet 1 1 1 1 1 Y R).ncard : ℝ) := by
  sorry

end GP2aLowerHalf
