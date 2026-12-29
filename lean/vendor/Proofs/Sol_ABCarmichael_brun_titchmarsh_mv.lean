/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichael.brun_titchmarsh_mv`, Prove2Me theorem 8197add1-dd59-520d-8bc6-47720bf69a35
  https://prove2.me/theorems/8197add1-dd59-520d-8bc6-47720bf69a35
Submission 53728fb5-7030-4c13-9bf7-c8dfe34ac0c9 by vincentmele,
  submitted 2026-12-23 09:08 UTC, accepted 2026-12-23 09:09 UTC.
Statement by vincentmele, published 2026-12-22 20:40 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 09:09 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichael_brun_titchmarsh_mv`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Theorems.Thm_ABCarmichael_p186t_small
import Theorems.Thm_ABCarmichael_p186t_large
open Real Filter
open scoped Topology

theorem _root_.P2MRelease.sol_ABCarmichael_brun_titchmarsh_mv (q : ℕ) (j : ℤ) (t z : ℝ) (hq : 1 ≤ q) (hqz : (q : ℝ) < z)
    (hj : IsCoprime j (q : ℤ)) (ht : 0 ≤ t) :
    ({p : ℕ | p.Prime ∧ t < p ∧ (p : ℝ) ≤ t + z ∧ (p : ℤ) ≡ j [ZMOD q]}.ncard : ℝ) ≤
      2 * z / ((Nat.totient q : ℝ) * Real.log (z / q)) := by
  rcases le_or_gt z (200 * q) with h | h
  · exact ABCarmichael.p186t_small q j t z hq hqz hj ht h
  · exact ABCarmichael.p186t_large q j t z hq hqz hj ht h
