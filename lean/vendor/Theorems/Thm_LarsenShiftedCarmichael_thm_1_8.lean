/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.thm_1_8`, Prove2Me theorem b30a6259-47e1-5d8d-bdb7-77b2ef1f2a10
  https://prove2.me/theorems/b30a6259-47e1-5d8d-bdb7-77b2ef1f2a10
Statement by vincentmele, published 2026-12-29 18:26 UTC.
Proof used: accepted submission 491685d7-8521-40b1-94c7-671cd175d98a by vincentmele,
  submitted 2026-12-30 05:44 UTC, accepted 2026-12-30 11:02 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_thm_1_8.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 18:26 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_thm_1_8`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_thm_1_8

namespace LarsenShiftedCarmichael

theorem thm_1_8 (m : ℕ) (hm : 0 < m) (r : ℤ) (hr : IsCompatible r m) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x ^ ((1 : ℝ) / 108 - ε) < (carmichaelCountAP r m x : ℝ) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_thm_1_8

end LarsenShiftedCarmichael
