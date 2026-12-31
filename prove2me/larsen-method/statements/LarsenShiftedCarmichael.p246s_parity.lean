import Mathlib

namespace LarsenShiftedCarmichael

theorem p246s_parity (v : ℤ) (W c : ℕ) (hW : 0 < W) (hWv : 8 * v ∣ (W : ℤ)) (hc4 : c % 4 = 3)
    (hcW : Nat.Coprime ((c - 1) / 2) (W / 2)) (hJ : jacobiSym v ((c - 1) / 2) = 1)
    (z : ℝ) (p : ℕ) (hp : p.Prime) (hpc : p ≡ c [MOD W]) (hz : (((p - 1) / 2 : ℕ) : ℝ) < z ^ 3)
    (hsift : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ (p - 1) / 2 → ¬ ℓ ∣ W → jacobiSym v ℓ = -1 → z ≤ (ℓ : ℝ)) :
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ (p - 1) / 2 → jacobiSym v ℓ = 1) ∨
    (∃ ℓ : ℕ, ℓ.Prime ∧ z ≤ (ℓ : ℝ) ∧ ℓ ^ 2 ∣ (p - 1) / 2) ∨
    (∃ s ℓ₁ ℓ₂ : ℕ, (∀ q ∈ s.primeFactors, ¬ q ∣ W ∧ jacobiSym v q = 1) ∧ ℓ₁.Prime ∧ ℓ₂.Prime ∧
      z ≤ (ℓ₁ : ℝ) ∧ ℓ₁ < ℓ₂ ∧ (p - 1) / 2 = s * ℓ₁ * ℓ₂) := by
  sorry

end LarsenShiftedCarmichael
