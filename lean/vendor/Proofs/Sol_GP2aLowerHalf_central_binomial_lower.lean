/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.central_binomial_lower`, Prove2Me theorem afde1476-ed80-5a41-a45a-4fbf786c5eff
  https://prove2.me/theorems/afde1476-ed80-5a41-a45a-4fbf786c5eff
Submission 82b0968c-f566-4677-86c8-b9fd4cfd3381 by vincentmele,
  submitted 2026-12-27 01:22 UTC, accepted 2026-12-27 01:25 UTC.
Statement by vincentmele, published 2026-12-26 21:04 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 01:25 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_central_binomial_lower`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib

theorem _root_.P2MRelease.sol_GP2aLowerHalf_central_binomial_lower (k : ℕ) :
    (2 : ℝ) ^ k / ((k : ℝ) + 1) ≤ (k.choose (k / 2) : ℝ) := by
  have hsum : ∑ i ∈ Finset.range (k + 1), k.choose i = 2 ^ k := Nat.sum_range_choose k
  have hle : ∑ i ∈ Finset.range (k + 1), k.choose i ≤ (k + 1) * k.choose (k / 2) := by
    calc ∑ i ∈ Finset.range (k + 1), k.choose i
        ≤ ∑ _i ∈ Finset.range (k + 1), k.choose (k / 2) :=
          Finset.sum_le_sum fun i _ => Nat.choose_le_middle i k
      _ = (k + 1) * k.choose (k / 2) := by simp
  have h : 2 ^ k ≤ (k + 1) * k.choose (k / 2) := hsum ▸ hle
  have h' : (2 : ℝ) ^ k ≤ ((k : ℝ) + 1) * (k.choose (k / 2) : ℝ) := by exact_mod_cast h
  rw [div_le_iff₀ (by positivity)]
  linarith
