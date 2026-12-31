/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.prop_4_1_seeds`, Prove2Me theorem 17a8dc51-d488-57c4-b1e2-225e5b5c6e2a
  https://prove2.me/theorems/17a8dc51-d488-57c4-b1e2-225e5b5c6e2a
Statement by vincentmele, published 2026-12-26 22:04 UTC.
Proof used: accepted submission 72f5eb7c-39a3-4e5e-8622-6b49ac348ff0 by vincentmele,
  submitted 2026-12-30 05:49 UTC, accepted 2026-12-30 11:02 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_prop_4_1_seeds.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-26 22:04 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_prop_4_1_seeds`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_prop_4_1_seeds

namespace LarsenShiftedCarmichael

theorem prop_4_1_seeds : SeedProperty (1 / 108) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_prop_4_1_seeds

end LarsenShiftedCarmichael
