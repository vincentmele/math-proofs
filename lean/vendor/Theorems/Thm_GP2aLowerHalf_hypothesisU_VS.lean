/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.hypothesisU_VS`, Prove2Me theorem d5bc783e-96bf-5592-a22e-15ef50d5498b
  https://prove2.me/theorems/d5bc783e-96bf-5592-a22e-15ef50d5498b
Statement by vincentmele, published 2026-12-26 21:08 UTC.
Proof used: accepted submission 1807a7ee-bae5-4d0d-80d3-ddc98d9a24f5 by vincentmele,
  submitted 2026-12-27 02:01 UTC, accepted 2026-12-27 02:07 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_hypothesisU_VS.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-26 21:08 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_hypothesisU_VS`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_hypothesisU_VS

namespace GP2aLowerHalf

theorem hypothesisU_VS (hU : HypothesisU) (B : ℝ) (hB : 2 < B) : VS B := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_hypothesisU_VS

end GP2aLowerHalf
