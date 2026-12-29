/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HigherCarmichael.howe_theorem_1`, Prove2Me theorem cdf5d56b-8534-570e-8340-a72558d27dd3
  https://prove2.me/theorems/cdf5d56b-8534-570e-8340-a72558d27dd3
Statement by vincentmele, published 2026-12-24 16:22 UTC.
Proof used: accepted submission a9d95572-37fb-40b4-9be4-efa87bffeb22 by vincentmele,
  submitted 2026-12-24 17:00 UTC, accepted 2026-12-24 17:00 UTC;
  its module is `vendor/Proofs/Sol_HigherCarmichael_howe_theorem_1.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-24 16:22 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HigherCarmichael_howe_theorem_1`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_howe_theorem_1
open Real Filter
open scoped Topology

namespace HigherCarmichael

theorem howe_theorem_1 (m n : ℕ) (hm : 1 ≤ m) (hn : 1 < n) (hnc : ¬ n.Prime) :
    ShuniaWilliams.IsCarmichaelOfOrder m n ↔ HoweCriterion m n := by p2m_close @P2MRelease.sol_HigherCarmichael_howe_theorem_1

end HigherCarmichael
