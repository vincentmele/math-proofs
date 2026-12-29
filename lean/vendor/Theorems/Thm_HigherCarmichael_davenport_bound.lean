/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HigherCarmichael.davenport_bound`, Prove2Me theorem 614ac437-6d53-57e7-8f34-e0651771fa57
  https://prove2.me/theorems/614ac437-6d53-57e7-8f34-e0651771fa57
Statement by vincentmele, published 2026-12-24 16:26 UTC.
Proof used: accepted submission c30aa5d8-8801-4654-a7d3-589a45c12dbb by vincentmele,
  submitted 2026-12-24 16:48 UTC, accepted 2026-12-24 16:48 UTC;
  its module is `vendor/Proofs/Sol_HigherCarmichael_davenport_bound.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-24 16:26 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HigherCarmichael_davenport_bound`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_davenport_bound
open Real Filter
open scoped Topology

namespace HigherCarmichael

theorem davenport_bound {G : Type} [CommGroup G] [Fintype G] (k : ℕ)
    (hk : (Monoid.exponent G : ℝ) * (1 + Real.log (Fintype.card G)) ≤ (k : ℝ)) (s : Fin k → G) :
    ∃ I : Finset (Fin k), I.Nonempty ∧ ∏ i ∈ I, s i = 1 := by p2m_close @P2MRelease.sol_HigherCarmichael_davenport_bound

end HigherCarmichael
