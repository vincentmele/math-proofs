import Mathlib


namespace L2Aux

open Finset Nat

end L2Aux

open L2Aux Filter
open Finset Nat

theorem solution (S : BoundingSieve) (μ : ℕ → ℝ)
    (hμ : ∀ n : ℕ, n ∣ S.prodPrimes → ∑ d ∈ n.divisors, μ d ≤ if n = 1 then 1 else 0) :
    S.totalMass * S.mainSum μ - S.errSum μ ≤ S.siftedSum := by
  have hP : S.prodPrimes ≠ 0 := BoundingSieve.prodPrimes_ne_zero
  have h1 : ∑ d ∈ divisors S.prodPrimes, μ d * S.multSum d ≤ S.siftedSum := by
    have caseB : ∑ n ∈ S.support, S.weights n * ∑ d ∈ (Nat.gcd S.prodPrimes n).divisors, μ d
        = ∑ n ∈ S.support, ∑ d ∈ divisors S.prodPrimes, if d ∣ n then S.weights n * μ d else 0 := by
      simp_rw [mul_sum, ← sum_filter]
      congr with n
      congr
      · rw [← Nat.divisors_filter_dvd_of_dvd hP (Nat.gcd_dvd_left _ _)]
        ext x; simp +contextual [Nat.dvd_gcd_iff]
    have caseC : ∑ n ∈ S.support, ∑ d ∈ divisors S.prodPrimes, (if d ∣ n then S.weights n * μ d else 0)
        = ∑ d ∈ divisors S.prodPrimes, μ d * S.multSum d := by
      rw [sum_comm]
      simp_rw [BoundingSieve.multSum, ← sum_filter, mul_sum, mul_comm]
    rw [← caseC, ← caseB]
    calc ∑ n ∈ S.support, S.weights n * ∑ d ∈ (Nat.gcd S.prodPrimes n).divisors, μ d
        ≤ ∑ n ∈ S.support, S.weights n * if Nat.gcd S.prodPrimes n = 1 then 1 else 0 := by
          gcongr with n
          exact hμ _ (Nat.gcd_dvd_left _ _)
      _ = S.siftedSum := S.siftedSum_eq_sum_support_mul_ite.symm
  have h2 : S.totalMass * S.mainSum μ - S.errSum μ ≤ ∑ d ∈ divisors S.prodPrimes, μ d * S.multSum d := by
    have : ∑ d ∈ divisors S.prodPrimes, μ d * S.multSum d
        = S.totalMass * S.mainSum μ + ∑ d ∈ divisors S.prodPrimes, μ d * S.rem d := by
      rw [BoundingSieve.mainSum, mul_sum, ← sum_add_distrib]
      congr with d
      rw [BoundingSieve.rem]
      ring
    rw [this, BoundingSieve.errSum]
    have : -∑ d ∈ divisors S.prodPrimes, |μ d| * |S.rem d| ≤ ∑ d ∈ divisors S.prodPrimes, μ d * S.rem d := by
      rw [← sum_neg_distrib]
      gcongr with d
      rw [← abs_mul]
      exact neg_abs_le _
    linarith
  linarith
