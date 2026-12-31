/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246f_expchoice`, Prove2Me theorem 6285107a-9e97-5e27-83bb-74d6d24e78c4
  https://prove2.me/theorems/6285107a-9e97-5e27-83bb-74d6d24e78c4
Statement by vincentmele, published 2026-12-30 04:42 UTC.
Proof used: accepted submission 3634121b-8cfb-490d-9780-ae8392d03572 by vincentmele,
  submitted 2026-12-30 04:49 UTC, accepted 2026-12-30 04:50 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246f_expchoice.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 04:42 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246f_expchoice`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246f_expchoice

namespace LarsenShiftedCarmichael

theorem p246f_expchoice (ι : ℝ) (hι : 0 < ι) (hι' : ι ≤ 1 / 1000) :
    (1 : ℝ) / 108 - ι ≤ (1 - 2 * ι) / (1 + 2 * ι) * (1 - ι) * ((1 / 18 - 3 * ι) * (1 - ι) * (1 / 5 - 5 * ι) / (6 / 5 - 5 * ι)) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246f_expchoice

end LarsenShiftedCarmichael
