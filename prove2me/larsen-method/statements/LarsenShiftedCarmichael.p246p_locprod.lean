import Mathlib

namespace LarsenShiftedCarmichael

theorem p246p_locprod :
    ∃ K : ℝ, 2 ≤ K ∧ ∀ (s : Finset ℕ), (∀ p ∈ s, p.Prime) → ∀ z₁ z₂ : ℝ, 2 ≤ z₁ → z₁ ≤ z₂ →
      ∏ p ∈ s.filter (fun p : ℕ => z₁ ≤ (p : ℝ) ∧ (p : ℝ) < z₂),
          (1 - (if p = 2 then (1 / 2 : ℝ) else 1 / ((p : ℝ) - 1)))⁻¹ ≤
        Real.log z₂ / Real.log z₁ * (1 + K / Real.log z₁) := by
  sorry

end LarsenShiftedCarmichael
