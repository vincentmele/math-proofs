/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ACarmichael.card_large_prime_divisors`, Prove2Me theorem 081c15c0-c437-5a8f-a38a-c7eed331e782
  https://prove2.me/theorems/081c15c0-c437-5a8f-a38a-c7eed331e782
Submission a039b873-3f42-45f7-b7d5-b05009bb24eb by vincentmele,
  submitted 2026-12-22 16:02 UTC, accepted 2026-12-22 16:03 UTC.
Statement by vincentmele, published 2026-12-22 15:44 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-22 16:03 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ACarmichael_card_large_prime_divisors`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
open Real Filter
open scoped Topology

theorem _root_.P2MRelease.sol_ACarmichael_card_large_prime_divisors (M : ℕ) (hM : M ≠ 0) (r : ℝ) (hr : 1 < r) :
    ((M.primeFactors.filter (fun p : ℕ => r < p)).card : ℝ) * Real.log r ≤ Real.log M := by
  set T := M.primeFactors.filter (fun p : ℕ => r < p) with hT
  have hdvd : (∏ p ∈ T, p) ∣ M := by
    apply Finset.prod_primes_dvd
    · intro p hp
      exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).prime
    · intro p hp
      exact Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hle : (∏ p ∈ T, p) ≤ M := Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hdvd
  have hpow : r ^ T.card ≤ ((∏ p ∈ T, p : ℕ) : ℝ) := by
    push_cast
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod
    · intro p hp; linarith
    · intro p hp; exact (Finset.mem_filter.mp hp).2.le
  have hMpos : (0:ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
  have hrpos : 0 < r ^ T.card := by positivity
  have hle' : ((∏ p ∈ T, p : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hle
  have := Real.log_le_log hrpos (hpow.trans hle')
  rwa [Real.log_pow] at this
