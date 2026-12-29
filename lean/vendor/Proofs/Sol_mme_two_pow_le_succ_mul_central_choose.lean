/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `mme_two_pow_le_succ_mul_central_choose`, Prove2Me theorem a2381689-cf99-433f-8540-4c1163dedec1
  https://prove2.me/theorems/a2381689-cf99-433f-8540-4c1163dedec1
Submission 27153d68-141b-49e4-b5b8-cd38aeda743c by marwahaha,
  submitted 2026-08-27 11:05 UTC, accepted 2026-08-27 11:05 UTC.
Statement by marwahaha, published 2026-08-27 11:04 UTC.
Licence: not confirmed; see NOTICE. This proof is dated 2026-08-27 11:05 UTC, before 2026-09-24 15:55 UTC,
  from when Prove2Me's terms put public contributions under the Apache License 2.0.
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_mme_two_pow_le_succ_mul_central_choose`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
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
