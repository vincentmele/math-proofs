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
