import Mathlib

namespace LarsenShiftedCarmichael

theorem p246j_two_inert (v : ℤ) (hv : Squarefree v) (hv1 : v ≠ 1) (W : ℕ) (hW : 0 < W) (hWv : 8 * v ∣ (W : ℤ)) :
    ∃ C₂ : ℝ, ∀ η : ℝ, 0 < η → η ≤ 1 / 6 → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      ({p : ℕ | p.Prime ∧ (p : ℝ) ≤ x ∧ ∃ s ℓ₁ ℓ₂ : ℕ, (∀ q ∈ s.primeFactors, ¬ q ∣ W ∧ jacobiSym v q = 1) ∧
          ℓ₁.Prime ∧ ℓ₂.Prime ∧ x ^ (1 / 2 - η) ≤ (ℓ₁ : ℝ) ∧ ℓ₁ < ℓ₂ ∧ (p + 1) / 2 = s * ℓ₁ * ℓ₂}.ncard : ℝ) ≤
        C₂ * η ^ ((3 : ℝ) / 2) * x / Real.log x ^ ((3 : ℝ) / 2) := by
  sorry

end LarsenShiftedCarmichael
