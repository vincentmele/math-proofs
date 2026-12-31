import Mathlib

namespace LarsenShiftedCarmichael

theorem p246j_sifted_lower (v : ℤ) (hv : Squarefree v) (hv1 : v ≠ 1) (W : ℕ) (hW : 0 < W) (hWv : 8 * v ∣ (W : ℤ)) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ η : ℝ, 0 < η → η ≤ 1 / 6 → ∃ x₀ : ℝ, ∀ c : ℕ, Nat.Coprime c W → ∀ x : ℝ, x₀ ≤ x →
      c₁ * Real.sqrt η * x / Real.log x ^ ((3 : ℝ) / 2) ≤
        ({p : ℕ | p.Prime ∧ (p : ℝ) ≤ x ∧ p ≡ c [MOD W] ∧ ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ (p + 1) / 2 → ¬ ℓ ∣ W →
          jacobiSym v ℓ = -1 → x ^ (1 / 2 - η) ≤ (ℓ : ℝ)}.ncard : ℝ) := by
  sorry

end LarsenShiftedCarmichael
