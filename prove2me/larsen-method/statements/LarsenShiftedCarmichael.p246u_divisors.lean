import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246u_divisors (q₀ : ℕ) (hq₀ : 0 < q₀) :
    ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ (w : ℕ) (Q : Finset ℕ),
      (∀ q ∈ Q, q.Prime ∧ Real.sqrt y ≤ q ∧ (q : ℝ) ≤ y) → 1 ≤ w → (w : ℝ) ≤ y ^ ((1 : ℝ) / 4) →
      2 * w < Q.card →
      (2 : ℝ) ^ w ≤ (((Nat.divisors (∏ q ∈ Q, q)).filter fun d => d.primeFactors.card = w).card : ℝ) ∧
      ∀ d ∈ (Nat.divisors (∏ q ∈ Q, q)).filter (fun d => d.primeFactors.card = w),
        Odd d ∧ (d : ℝ) ≤ y ^ w ∧ d ≤ 2 * Nat.totient d ∧ Nat.Coprime d q₀ ∧ d.primeFactors ⊆ Q ∧
        ∀ d' ∈ (Nat.divisors (∏ q ∈ Q, q)).filter (fun d => d.primeFactors.card = w),
          ∏ p ∈ (d * d').primeFactors, (1 + 6 / (p : ℝ)) ≤ 3 := by
  sorry

end LarsenShiftedCarmichael
