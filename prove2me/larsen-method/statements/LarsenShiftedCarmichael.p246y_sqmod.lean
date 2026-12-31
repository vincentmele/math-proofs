import Mathlib

namespace LarsenShiftedCarmichael

theorem p246y_sqmod (M : ℕ) (hM : Odd M) (u : ℤ)
    (hu : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ M → jacobiSym u ℓ = 1) : IsSquare ((u : ZMod M)) := by
  sorry

end LarsenShiftedCarmichael
