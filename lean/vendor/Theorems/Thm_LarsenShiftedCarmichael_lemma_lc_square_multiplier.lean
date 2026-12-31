/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.lemma_lc_square_multiplier`, Prove2Me theorem 8b061875-3a17-5c84-b4f9-aa5d851a2af8
  https://prove2.me/theorems/8b061875-3a17-5c84-b4f9-aa5d851a2af8
Statement by vincentmele, published 2026-12-30 19:00 UTC.
Proof used: accepted submission 0a77b153-5784-47d7-a8f1-0faa814d605c by vincentmele,
  submitted 2026-12-30 19:46 UTC, accepted 2026-12-30 19:50 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_lemma_lc_square_multiplier.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 19:00 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_lemma_lc_square_multiplier`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelLC
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_lemma_lc_square_multiplier

namespace LarsenShiftedCarmichael

theorem lemma_lc_square_multiplier : LCSquareMultiplierProperty := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_lemma_lc_square_multiplier

end LarsenShiftedCarmichael
