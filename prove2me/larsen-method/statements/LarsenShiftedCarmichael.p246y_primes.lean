import Mathlib

namespace LarsenShiftedCarmichael

theorem p246y_primes (q g : ℕ) (hq : 0 < q) (hgodd : Odd g) (n : ℕ) (as : ℕ → ℤ)
    (has : ∀ i < n, Int.gcd (as i) (Nat.lcm q 4) = 1 ∧ as i ≡ 3 [ZMOD 4] ∧
      ∀ ℓ ∈ q.primeFactors, ℓ ≠ 2 → ¬ (ℓ : ℤ) ∣ as i - 1) :
    ∃ S : Finset ℕ, S.card = n ∧
      (∀ p ∈ S, p.Prime ∧ p % 4 = 3 ∧ max 3 (max q g) < p ∧
        Nat.Coprime ((p - 1) / 2) (3 * q * g * ∏ p' ∈ S, p')) ∧
      ((∏ p ∈ S, p : ℕ) : ℤ) ≡ ∏ i ∈ Finset.range n, as i [ZMOD q] := by
  sorry

end LarsenShiftedCarmichael
