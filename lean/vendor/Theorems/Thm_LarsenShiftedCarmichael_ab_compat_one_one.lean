/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.ab_compat_one_one`, Prove2Me theorem 1970e3f9-8742-5d30-9b6c-fdbcfa577e5a
  https://prove2.me/theorems/1970e3f9-8742-5d30-9b6c-fdbcfa577e5a
Statement by vincentmele, published 2026-12-31 02:24 UTC.
Proof used: accepted submission e90c7a6b-48c8-45af-bd31-1304c38cbe0d by vincentmele,
  submitted 2026-12-31 02:38 UTC, accepted 2026-12-31 02:40 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_ab_compat_one_one.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-31 02:24 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_ab_compat_one_one`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import Definitions.Def_LarsenShiftedCarmichaelAB
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_ab_compat_one_one

namespace LarsenShiftedCarmichael

theorem ab_compat_one_one (m : ℕ) (hm : 0 < m) (r : ℤ) : IsABCompatible 1 1 r m ↔ IsCompatible r m := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_ab_compat_one_one

end LarsenShiftedCarmichael
