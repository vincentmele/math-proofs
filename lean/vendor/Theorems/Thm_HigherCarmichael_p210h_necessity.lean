/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HigherCarmichael.p210h_necessity`, Prove2Me theorem c3a951fc-44bd-50cc-914c-5415bb9201d7
  https://prove2.me/theorems/c3a951fc-44bd-50cc-914c-5415bb9201d7
Statement by vincentmele, published 2026-12-24 16:57 UTC.
Proof used: accepted submission 42310da2-604e-4846-b676-e922edf32726 by vincentmele,
  submitted 2026-12-24 16:59 UTC, accepted 2026-12-24 16:59 UTC;
  its module is `vendor/Proofs/Sol_HigherCarmichael_p210h_necessity.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-24 16:57 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HigherCarmichael_p210h_necessity`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_p210h_necessity
open Real Filter
open scoped Topology

namespace HigherCarmichael

theorem p210h_necessity (m n : ℕ) (hm : 1 ≤ m) (hn : 1 < n)
    (hc : ShuniaWilliams.IsCarmichaelOfOrder m n) : HoweCriterion m n := by
  p2m_close @P2MRelease.sol_HigherCarmichael_p210h_necessity

end HigherCarmichael
