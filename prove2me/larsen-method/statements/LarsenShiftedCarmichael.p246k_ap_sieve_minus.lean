import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246k_ap_sieve_minus (d r : ℕ) (b : ℤ) (x z : ℝ) (hd : 0 < d) (hdev : Even d) (hr : 0 < r)
    (hcop : Int.gcd (b * d - 1) r = 1) (hbr : Int.gcd b r = 1) :
    ∃ S : BoundingSieve,
      (∀ p ∈ S.prodPrimes.primeFactors, (p : ℝ) < z) ∧
      (∀ p : ℕ, p.Prime → p ∣ S.prodPrimes →
        S.nu p ≤ 1 / (p : ℝ) + 2 / (p : ℝ) ^ 2 ∧ S.nu p ≤ 1 / 2) ∧
      S.totalMass = (Nat.primeCounting ⌊(d : ℝ) * x⌋₊ : ℝ) / (Nat.totient (d * r) : ℝ) ∧
      (∀ e ∈ S.prodPrimes.divisors, |S.rem e| ≤ apError ((d : ℝ) * x) (d * r * e)) ∧
      S.siftedSum ≤
        ({k : ℕ | 1 ≤ k ∧ (k : ℝ) ≤ x ∧ (k : ℤ) ≡ b [ZMOD r] ∧ (d * k - 1).Prime ∧
          z ≤ (k.minFac : ℝ)}.ncard : ℝ) + 2 := by
  sorry

end LarsenShiftedCarmichael
