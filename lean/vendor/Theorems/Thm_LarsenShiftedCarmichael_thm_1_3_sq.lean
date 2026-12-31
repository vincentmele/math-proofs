/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.thm_1_3_sq`, Prove2Me theorem ce8f2ad8-4e79-516b-bc04-736e25926d18
  https://prove2.me/theorems/ce8f2ad8-4e79-516b-bc04-736e25926d18
Statement by vincentmele, published 2026-12-30 17:57 UTC.
Proof used: accepted submission 3f2e4f7c-a3cd-4ca9-a242-41a414a35d66 by vincentmele,
  submitted 2026-12-30 18:13 UTC, accepted 2026-12-30 18:15 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_thm_1_3_sq.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 17:57 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_thm_1_3_sq`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelSq
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_thm_1_3_sq

namespace LarsenShiftedCarmichael

theorem thm_1_3_sq (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : Odd b)
    (hP : ∃ P : ℕ, SquareMultiplier a b P) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x ^ ((1 : ℝ) / 108 - ε) < ABCarmichael.countPrimeTo a b (2 * b) x := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_thm_1_3_sq

end LarsenShiftedCarmichael
