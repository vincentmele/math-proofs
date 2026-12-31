import Mathlib

namespace LarsenShiftedCarmichael

theorem p246s_inert_omega (v : ℤ) (hv : Squarefree v) (hv1 : v ≠ 1) (W : ℕ) (hW : 0 < W) (hWv : 8 * v ∣ (W : ℤ)) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ z₁ z₂ : ℝ, 2 ≤ z₁ → z₁ ≤ z₂ → ∀ F : Finset ℕ,
      (∀ p ∈ F, p.Prime ∧ ¬ p ∣ W ∧ jacobiSym v p = -1 ∧ z₁ ≤ (p : ℝ) ∧ (p : ℝ) < z₂) →
      ∏ p ∈ F, (1 - 1 / ((p : ℝ) - 1))⁻¹ ≤
        Real.sqrt (Real.log z₂ / Real.log z₁) * (1 + K / Real.log z₁) := by
  sorry

end LarsenShiftedCarmichael
