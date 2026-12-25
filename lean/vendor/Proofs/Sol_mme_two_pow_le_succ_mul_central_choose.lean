import Mathlib.Data.Nat.Choose.Sum

open BigOperators Finset

set_option autoImplicit false
set_option warningAsError true

theorem _root_.P2MRelease.sol_mme_two_pow_le_succ_mul_central_choose (n : ℕ) :
    2 ^ n ≤ (n + 1) * Nat.choose n (n / 2) := by
  rw [← Nat.sum_range_choose]
  calc
    (∑ k ∈ range (n + 1), Nat.choose n k) ≤
        ∑ _k ∈ range (n + 1), Nat.choose n (n / 2) := by
      apply Finset.sum_le_sum
      intro k _hk
      exact Nat.choose_le_middle k n
    _ = (n + 1) * Nat.choose n (n / 2) := by simp
