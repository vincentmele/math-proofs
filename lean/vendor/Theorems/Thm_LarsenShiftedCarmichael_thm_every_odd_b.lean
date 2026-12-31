/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.thm_every_odd_b`, Prove2Me theorem cc1db2f1-a162-5660-b961-9933599e5dd1
  https://prove2.me/theorems/cc1db2f1-a162-5660-b961-9933599e5dd1
Statement by vincentmele, published 2026-12-30 17:59 UTC.
Proof used: accepted submission a3ed1b9a-7cbe-41a8-a123-0b26497dc7a8 by vincentmele,
  submitted 2026-12-30 18:31 UTC, accepted 2026-12-30 18:32 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_thm_every_odd_b.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 17:59 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_thm_every_odd_b`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_thm_every_odd_b

namespace LarsenShiftedCarmichael

theorem thm_every_odd_b (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : Odd b) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x ^ ((1 : ℝ) / 108 - ε) < ABCarmichael.countPrimeTo a b (2 * b) x := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_thm_every_odd_b

end LarsenShiftedCarmichael
