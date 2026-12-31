/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.thm_every_odd_b`, Prove2Me theorem cc1db2f1-a162-5660-b961-9933599e5dd1
  https://prove2.me/theorems/cc1db2f1-a162-5660-b961-9933599e5dd1
Submission a3ed1b9a-7cbe-41a8-a123-0b26497dc7a8 by vincentmele,
  submitted 2026-12-30 18:31 UTC, accepted 2026-12-30 18:32 UTC.
Statement by vincentmele, published 2026-12-30 17:59 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 18:32 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_thm_every_odd_b`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelSq
import Theorems.Thm_LarsenShiftedCarmichael_square_multiplier_E
import Theorems.Thm_LarsenShiftedCarmichael_thm_1_3_sq

open LarsenShiftedCarmichael

private theorem p246j_sqm_one (a b : ℤ) (hE : ¬ InE b) : SquareMultiplier a b 1 := by
  have h1 : multModulus a 1 = 1 := by simp [multModulus, lambdaA]
  refine ⟨one_pos, squarefree_one, odd_one, by simp, ?_, ?_, ?_⟩
  · rw [h1]; simp
  · rw [h1]
    exact ⟨0, Subsingleton.elim _ _⟩
  · simpa using hE

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_thm_every_odd_b (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : Odd b) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x ^ ((1 : ℝ) / 108 - ε) < ABCarmichael.countPrimeTo a b (2 * b) x := by
  by_cases hE : InE b
  · exact thm_1_3_sq a b ha hb (square_multiplier_E a b ha hE) ε hε
  · exact thm_1_3_sq a b ha hb ⟨1, p246j_sqm_one a b hE⟩ ε hε
