/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.square_multiplier_E`, Prove2Me theorem 5873dcc0-49e8-566c-a1ed-4fc594d20497
  https://prove2.me/theorems/5873dcc0-49e8-566c-a1ed-4fc594d20497
Statement by vincentmele, published 2026-12-30 17:59 UTC.
Proof used: accepted submission 99d177ef-c5ab-4e72-9156-979f624189b5 by vincentmele,
  submitted 2026-12-30 18:29 UTC, accepted 2026-12-30 18:30 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_square_multiplier_E.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 17:59 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_square_multiplier_E`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelSq
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_square_multiplier_E

namespace LarsenShiftedCarmichael

theorem square_multiplier_E (a b : ℤ) (ha : a = 1 ∨ a = -1) (hbE : InE b) :
    ∃ P : ℕ, SquareMultiplier a b P := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_square_multiplier_E

end LarsenShiftedCarmichael
