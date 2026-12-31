/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246g_l2_sieve_lower`, Prove2Me theorem 58459528-aace-5991-a9fd-731a6fa78fd7
  https://prove2.me/theorems/58459528-aace-5991-a9fd-731a6fa78fd7
Submission a41e7529-c68f-4f62-96cb-61d55cb8e9c1 by vincentmele,
  submitted 2026-12-29 17:44 UTC, accepted 2026-12-29 17:45 UTC.
Statement by vincentmele, published 2026-12-29 17:40 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 17:45 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246g_l2_sieve_lower`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib


namespace L2Aux

open Finset Nat

end L2Aux

open L2Aux Filter
open Finset Nat

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246g_l2_sieve_lower (S : BoundingSieve) (μ : ℕ → ℝ)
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
