import Mathlib

namespace LarsenShiftedCarmichael

theorem p246j_square_count (x z : ℝ) (hx : 0 ≤ x) (hz : 1 ≤ z) :
    ({p : ℕ | p.Prime ∧ (p : ℝ) ≤ x ∧ ∃ ℓ : ℕ, ℓ.Prime ∧ z ≤ (ℓ : ℝ) ∧ ℓ ^ 2 ∣ (p + 1) / 2}.ncard : ℝ) ≤
      (x + 1) / z := by
  sorry

end LarsenShiftedCarmichael
