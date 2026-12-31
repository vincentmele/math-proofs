/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.ab_compat_minus_minus`, Prove2Me theorem c59f5c4c-d9de-5357-99f4-c3b75fe3dc7f
  https://prove2.me/theorems/c59f5c4c-d9de-5357-99f4-c3b75fe3dc7f
Statement by vincentmele, published 2026-12-31 02:25 UTC.
Proof used: accepted submission 72262d3a-d9a3-4933-b7da-77132d510435 by vincentmele,
  submitted 2026-12-31 02:40 UTC, accepted 2026-12-31 02:42 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_ab_compat_minus_minus.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-31 02:25 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_ab_compat_minus_minus`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelLC
import Definitions.Def_LarsenShiftedCarmichaelAB
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_ab_compat_minus_minus

namespace LarsenShiftedCarmichael

theorem ab_compat_minus_minus (m : ℕ) (hm : 0 < m) (r : ℤ) :
    IsABCompatible (-1) (-1) r m ↔ IsLCCompatible r m := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_ab_compat_minus_minus

end LarsenShiftedCarmichael
