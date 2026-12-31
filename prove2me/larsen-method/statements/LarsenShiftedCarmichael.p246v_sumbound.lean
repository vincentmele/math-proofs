import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246v_sumbound (A : ℕ) (hA : 1 ≤ A) (γ : ℝ) (hγ : 1 ≤ γ) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 3)
    (c : ℝ) (hc : 0 < c) (s : ℕ → ℕ)
    (hs : ∀ X : ℕ, vaughanSum (Real.exp (c * Real.sqrt (Real.log X))) (Real.sqrt X) X (s X)
        (fun X' => 1 / X') ≤ 1 / Real.exp (c * Real.sqrt (Real.log X))) :
    ∃ K x₁ : ℝ, 0 ≤ K ∧ ∀ x : ℝ, x₁ ≤ x → ∀ (T D₀ : ℝ) (N w : ℕ), Squarefree N →
      (∀ p ∈ N.primeFactors, 3 ≤ p ∧ (p : ℝ) ≤ Real.log x ^ γ) → 2 * w < N.primeFactors.card →
      1 ≤ D₀ → T ≤ Real.sqrt x → x ^ (6 * δ) ≤ D₀ * x →
      (∀ d ∈ (Nat.divisors N).filter (fun d => d.primeFactors.card = w),
          D₀ ≤ (d : ℝ) ∧ (d : ℝ) ≤ T ∧ (d : ℝ) ≤ 2 * (Nat.totient d : ℝ)) →
      (Nat.gcd (s ⌊T * x⌋₊) N : ℝ) < (s ⌊T * x⌋₊ : ℝ) / Real.log x ^ (2 * A) →
      ∑ d ∈ (Nat.divisors N).filter (fun d => d.primeFactors.card = w),
          ∑ q ∈ (Finset.Icc 1 ⌊x ^ δ⌋₊).filter (fun q => 2 * d ∣ q), apError ((d : ℝ) * x) q ≤
        K * (((Nat.divisors N).filter fun d => d.primeFactors.card = w).card : ℝ) * x *
          ((1 + Real.log x) ^ 6 / Real.log x ^ (2 * A) +
            (1 + Real.log x) ^ 2 * Real.exp (-(c * Real.sqrt (Real.log x - 1))) +
            (1 + Real.log x) ^ 2 * Real.exp (2 * c * Real.sqrt (2 * Real.log x)) / x ^ ((1 : ℝ) / 4) +
            (1 + Real.log x) ^ 7 * Real.log x ^ (2 * A) *
              (1 / 2 : ℝ) ^ ((c * Real.sqrt (Real.log x - 1) - 2 * A * Real.log (Real.log x)) /
                (γ * Real.log (Real.log x))) +
            Real.log x * x ^ δ / Real.sqrt x) := by
  sorry

end LarsenShiftedCarmichael
