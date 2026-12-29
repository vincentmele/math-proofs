/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.hypothesisU_VS_all`, Prove2Me theorem 96b0d3d1-b736-5094-bc8f-9710f30bf35d
  https://prove2.me/theorems/96b0d3d1-b736-5094-bc8f-9710f30bf35d
Statement by vincentmele, published 2026-12-27 02:18 UTC.
Proof used: accepted submission ae8c316b-da5f-4288-a8dd-0bf255de5560 by vincentmele,
  submitted 2026-12-27 13:24 UTC, accepted 2026-12-27 13:30 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_hypothesisU_VS_all.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 02:18 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_hypothesisU_VS_all`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_hypothesisU_VS_all

namespace GP2aLowerHalf

theorem hypothesisU_VS_all (hU : HypothesisU) (B : ℝ) (hB : 1 < B) : VS B := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_hypothesisU_VS_all

end GP2aLowerHalf
