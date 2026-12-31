/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246j_sqmult_c`, Prove2Me theorem d024d21b-34c3-589b-bccd-fbe69f4f5e0f
  https://prove2.me/theorems/d024d21b-34c3-589b-bccd-fbe69f4f5e0f
Statement by vincentmele, published 2026-12-30 18:17 UTC.
Proof used: accepted submission 26cbe4cc-0a6d-4c32-a7ee-0235391e5724 by vincentmele,
  submitted 2026-12-30 18:28 UTC, accepted 2026-12-30 18:29 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246j_sqmult_c.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 18:17 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246j_sqmult_c`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelSq
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246j_sqmult_c

namespace LarsenShiftedCarmichael

theorem p246j_sqmult_c (s : ℤ) (hs : Odd s) : ∃ P : ℕ, P.Prime ∧ SquareMultiplier (-1) (-3 * s ^ 2) P := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246j_sqmult_c

end LarsenShiftedCarmichael
