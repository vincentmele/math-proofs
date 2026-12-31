/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246j_sqmult_a`, Prove2Me theorem 4b9a7b0b-0d50-5aad-9c52-13bb9c2dbc89
  https://prove2.me/theorems/4b9a7b0b-0d50-5aad-9c52-13bb9c2dbc89
Statement by vincentmele, published 2026-12-30 18:14 UTC.
Proof used: accepted submission 38e314c7-d9c2-4b9c-8ed8-96253bb29777 by vincentmele,
  submitted 2026-12-30 18:15 UTC, accepted 2026-12-30 18:17 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246j_sqmult_a.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 18:14 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246j_sqmult_a`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelSq
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246j_sqmult_a

namespace LarsenShiftedCarmichael

theorem p246j_sqmult_a (s : ℤ) (hs : Odd s) : ∃ P : ℕ, P.Prime ∧ SquareMultiplier (-1) (-s ^ 2) P := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246j_sqmult_a

end LarsenShiftedCarmichael
