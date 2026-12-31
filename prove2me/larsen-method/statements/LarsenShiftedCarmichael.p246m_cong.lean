import Mathlib

namespace LarsenShiftedCarmichael

theorem p246m_cong (K : ℕ) (hK : 0 < K) (c : ℤ) (hc4 : c % 4 = 3)
    (hcK : ∀ ℓ ∈ K.primeFactors, ¬ (ℓ : ℤ) ∣ c ∧ ¬ (ℓ : ℤ) ∣ c - 1) (p : ℕ) (hp : p.Prime)
    (hpK : 2 * K < p) :
    ∃ b : ℤ, (∀ k : ℕ, (k : ℤ) ≡ b [ZMOD ((2 * K : ℕ) : ℤ)] →
        ((2 * p * k + 1 : ℕ) : ℤ) ≡ c [ZMOD ((4 * K : ℕ) : ℤ)]) ∧
      Int.gcd (b * ((2 * p : ℕ) : ℤ) + 1) ((2 * K : ℕ) : ℤ) = 1 ∧
      Int.gcd b ((2 * K : ℕ) : ℤ) = 1 := by
  sorry

end LarsenShiftedCarmichael
