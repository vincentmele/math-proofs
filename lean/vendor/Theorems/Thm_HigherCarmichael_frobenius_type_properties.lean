/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HigherCarmichael.frobenius_type_properties`, Prove2Me theorem be77a6ae-7609-53a9-9aae-11c1aaf50b23
  https://prove2.me/theorems/be77a6ae-7609-53a9-9aae-11c1aaf50b23
Statement by vincentmele, published 2026-12-24 16:23 UTC.
Proof used: accepted submission 036e71bb-973f-412a-a93b-a26baf8b3d83 by vincentmele,
  submitted 2026-12-24 16:47 UTC, accepted 2026-12-24 17:00 UTC;
  its module is `vendor/Proofs/Sol_HigherCarmichael_frobenius_type_properties.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-24 16:23 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HigherCarmichael_frobenius_type_properties`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_frobenius_type_properties
open Real Filter
open scoped Topology

namespace HigherCarmichael

theorem frobenius_type_properties (n : ℕ) (h : IsFrobeniusType n) :
    ShuniaWilliams.IsCarmichaelOfOrder 3 n ∧ ¬ IsRigidCarmichael 3 n ∧
      ShuniaWilliams.IsWilliamsNumber n := by p2m_close @P2MRelease.sol_HigherCarmichael_frobenius_type_properties

end HigherCarmichael
