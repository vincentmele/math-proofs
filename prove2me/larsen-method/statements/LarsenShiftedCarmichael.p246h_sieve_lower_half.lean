import Mathlib

namespace LarsenShiftedCarmichael

theorem p246h_sieve_lower_half :
    ∃ (C : ℝ → ℝ) (γ : ℝ), 0 < γ ∧ ∀ (S : BoundingSieve) (K : ℝ), 1 ≤ K → 0 ≤ S.totalMass →
    (∀ z₁ z₂ : ℝ, 2 ≤ z₁ → z₁ ≤ z₂ →
      ∏ p ∈ S.prodPrimes.primeFactors.filter (fun p : ℕ => z₁ ≤ (p : ℝ) ∧ (p : ℝ) < z₂),
        (1 - S.nu p)⁻¹ ≤
        Real.sqrt (Real.log z₂ / Real.log z₁) * (1 + K / Real.log z₁)) →
    ∀ (D : ℕ) (z : ℝ), 2 ≤ z → (∀ p ∈ S.prodPrimes.primeFactors, (p : ℝ) < z) →
      1 ≤ Real.log D / Real.log z → Real.log D / Real.log z ≤ 3 →
      S.totalMass * (∏ p ∈ S.prodPrimes.primeFactors, (1 - S.nu p)) *
          (Real.sqrt 2 * Real.sqrt (Real.log D / Real.log z - 1) / (Real.log D / Real.log z) -
            C K * Real.log z ^ (-γ)) -
        ∑ d ∈ S.prodPrimes.divisors.filter (fun d : ℕ => d < D), |S.rem d| ≤ S.siftedSum := by
  sorry

end LarsenShiftedCarmichael
