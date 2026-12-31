import Mathlib

namespace LarsenShiftedCarmichael

theorem p246m_dyadic :
    ∃ c z₀ : ℝ, 0 < c ∧ ∀ z : ℝ, z₀ ≤ z →
      c * z / Real.log z ≤ ({p : ℕ | p.Prime ∧ z / 2 ≤ (p : ℝ) ∧ (p : ℝ) ≤ z}.ncard : ℝ) := by
  sorry

end LarsenShiftedCarmichael
