/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.thm_1_3`, Prove2Me theorem b5bf93b3-84e9-53eb-acb7-5ebe102c6989
  https://prove2.me/theorems/b5bf93b3-84e9-53eb-acb7-5ebe102c6989
Submission 39774a14-2fb8-4306-94b0-6cd0fd881ebc by vincentmele,
  submitted 2026-12-28 01:39 UTC, accepted 2026-12-30 11:02 UTC.
Statement by vincentmele, published 2026-12-26 21:30 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 11:02 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_thm_1_3`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_thm_1_3_from_prop_4_1
import Theorems.Thm_LarsenShiftedCarmichael_prop_4_1_seeds

open LarsenShiftedCarmichael

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_thm_1_3 (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : Odd b)
    (hP : ∃ P : ℕ, AdmissibleMultiplier a b P) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x ^ ((1 : ℝ) / 108 - ε) < ABCarmichael.countPrimeTo a b (2 * b) x :=
  thm_1_3_from_prop_4_1 prop_4_1_seeds a b ha hb hP ε hε
