/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246j_sqmult_b`, Prove2Me theorem b23297f2-f778-53c9-a529-d409afea7041
  https://prove2.me/theorems/b23297f2-f778-53c9-a529-d409afea7041
Statement by vincentmele, published 2026-12-30 18:15 UTC.
Proof used: accepted submission 1edb857e-2fbd-4916-9f6b-fb2e38c1eb09 by vincentmele,
  submitted 2026-12-30 18:19 UTC, accepted 2026-12-30 18:24 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246j_sqmult_b.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 18:15 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246j_sqmult_b`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelSq
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246j_sqmult_b

namespace LarsenShiftedCarmichael

theorem p246j_sqmult_b (s : ℤ) (hs : Odd s) : ∃ P : ℕ, P.Prime ∧ SquareMultiplier 1 (-s ^ 2) P := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246j_sqmult_b

end LarsenShiftedCarmichael
