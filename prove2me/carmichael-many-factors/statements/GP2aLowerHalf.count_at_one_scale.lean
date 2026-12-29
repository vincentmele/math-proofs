import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf

namespace GP2aLowerHalf

theorem count_at_one_scale (hGRH : ABCarmichael.GRHStatement) (B : ℝ) (hB : 2 < B) (hVS : VS B)
    (τ : ℝ) (hτ : 0 < τ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Ystar : ℝ, ∀ Y : ℝ, Ystar ≤ Y → ∀ R : ℕ,
      Real.log Y ^ (B - 1 + τ) ≤ (R : ℝ) → (R : ℝ) ≤ Real.log Y ^ (1 / τ) →
        Y ^ ((1 - 1 / B - ε) * R) ≤ ((ABCarmichaelOmega.exactOmegaSet 1 1 1 1 1 Y R).ncard : ℝ) := by
  sorry

end GP2aLowerHalf
