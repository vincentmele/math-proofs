import Mathlib

namespace LarsenShiftedCarmichael

theorem p246s_abel (c : ℕ → ℝ) (C : ℝ)
    (hc : ∀ t : ℝ, 2 ≤ t → |∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k| ≤ C * t / Real.log t ^ 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z₁ z₂ : ℝ, 2 ≤ z₁ → z₁ ≤ z₂ →
      |∑ k ∈ Finset.Ioc ⌊z₁⌋₊ ⌊z₂⌋₊, c k / k| ≤ K / Real.log z₁ := by
  sorry

end LarsenShiftedCarmichael
