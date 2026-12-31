/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.ab_square_multiplier`, Prove2Me theorem 8b796d0b-0c9a-5d4d-8a86-6e4e4d9699cc
  https://prove2.me/theorems/8b796d0b-0c9a-5d4d-8a86-6e4e4d9699cc
Statement by vincentmele, published 2026-12-31 02:20 UTC.
Proof used: accepted submission c926c609-1fa0-4cce-8244-4d43aa749e58 by vincentmele,
  submitted 2026-12-31 02:57 UTC, accepted 2026-12-31 02:59 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_ab_square_multiplier.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-31 02:20 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_ab_square_multiplier`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelAB
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_ab_square_multiplier

namespace LarsenShiftedCarmichael

theorem ab_square_multiplier (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : Odd b) : ABSquareMultiplierProperty a b := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_ab_square_multiplier

end LarsenShiftedCarmichael
