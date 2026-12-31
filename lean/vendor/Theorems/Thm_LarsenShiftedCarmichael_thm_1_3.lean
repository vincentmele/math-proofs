/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.thm_1_3`, Prove2Me theorem b5bf93b3-84e9-53eb-acb7-5ebe102c6989
  https://prove2.me/theorems/b5bf93b3-84e9-53eb-acb7-5ebe102c6989
Statement by vincentmele, published 2026-12-26 21:30 UTC.
Proof used: accepted submission 39774a14-2fb8-4306-94b0-6cd0fd881ebc by vincentmele,
  submitted 2026-12-28 01:39 UTC, accepted 2026-12-30 11:02 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_thm_1_3.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-26 21:30 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_thm_1_3`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_thm_1_3

namespace LarsenShiftedCarmichael

theorem thm_1_3 (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : Odd b)
    (hP : ∃ P : ℕ, AdmissibleMultiplier a b P) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x ^ ((1 : ℝ) / 108 - ε) < ABCarmichael.countPrimeTo a b (2 * b) x := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_thm_1_3

end LarsenShiftedCarmichael
