/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HigherCarmichael.howe_construction`, Prove2Me theorem 52ac97ac-916e-5501-af02-2799b8d0fd8c
  https://prove2.me/theorems/52ac97ac-916e-5501-af02-2799b8d0fd8c
Statement by vincentmele, published 2026-12-24 16:22 UTC.
Proof used: accepted submission 3169ee04-ef6f-4e5a-a5ee-09e4a7f0eeb3 by vincentmele,
  submitted 2026-12-24 16:46 UTC, accepted 2026-12-24 17:00 UTC;
  its module is `vendor/Proofs/Sol_HigherCarmichael_howe_construction.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-24 16:22 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HigherCarmichael_howe_construction`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_howe_construction
open Real Filter
open scoped Topology

namespace HigherCarmichael

theorem howe_construction (m L n : ℕ) (hm : 1 ≤ m) (hL : 1 ≤ L) (hC : InHoweC m L n)
    (hnp : ¬ n.Prime) : IsRigidCarmichael m n := by p2m_close @P2MRelease.sol_HigherCarmichael_howe_construction

end HigherCarmichael
