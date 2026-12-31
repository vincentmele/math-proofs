import Mathlib

namespace LarsenShiftedCarmichael

theorem p246m_member (K : ℕ) (c : ℤ) (hc4 : c % 4 = 3) (y ι : ℝ) (p k : ℕ) (hp : p.Prime)
    (hk1 : 1 < k) (hpk : ¬ p ∣ k) (hsq : Squarefree k) (hpr : (2 * p * k + 1).Prime)
    (hcong : ((2 * p * k + 1 : ℕ) : ℤ) ≡ c [ZMOD ((4 * K : ℕ) : ℤ)])
    (hy : ((2 * p * k + 1 : ℕ) : ℝ) ≤ y) (hpW : y ^ ((1 : ℝ) / 6 - ι) ≤ (p : ℝ))
    (hkW : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ k → y ^ ((1 : ℝ) / 6 - ι) ≤ (ℓ : ℝ)) :
    (2 * p * k + 1).Prime ∧ ((2 * p * k + 1 : ℕ) : ℝ) ≤ y ∧
      ((2 * p * k + 1 : ℕ) : ℤ) ≡ c [ZMOD ((4 * K : ℕ) : ℤ)] ∧
      Odd ((2 * p * k + 1 - 1) / 2) ∧ Squarefree ((2 * p * k + 1 - 1) / 2) ∧
      2 ≤ ((2 * p * k + 1 - 1) / 2).primeFactors.card ∧
      ∀ ℓ ∈ ((2 * p * k + 1 - 1) / 2).primeFactors, y ^ ((1 : ℝ) / 6 - ι) ≤ (ℓ : ℝ) := by
  sorry

end LarsenShiftedCarmichael
