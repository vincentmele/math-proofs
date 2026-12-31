import Mathlib

namespace LarsenShiftedCarmichael

theorem p246a_lc_prime (q g : ℕ) (hq : 0 < q) (hgodd : Odd g) (a₁ : ℤ)
    (ha : Int.gcd a₁ (Nat.lcm q 4) = 1) (ha4 : a₁ ≡ 1 [ZMOD 4])
    (ha1 : ∀ ℓ ∈ q.primeFactors, ℓ ≠ 2 → ¬ (ℓ : ℤ) ∣ a₁ + 1) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ (p : ℤ) ≡ a₁ [ZMOD (Nat.lcm q 4 : ℕ)] ∧ p % 4 = 1 ∧
      Nat.Coprime ((p + 1) / 2) (3 * q * g * p) := by
  sorry

end LarsenShiftedCarmichael
