/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.montgomery_APstar`, Prove2Me theorem f291e720-83e0-5974-b22b-63f4cac50a0d
  https://prove2.me/theorems/f291e720-83e0-5974-b22b-63f4cac50a0d
Statement by vincentmele, published 2026-12-27 02:23 UTC.
Proof used: accepted submission f8248348-be61-49fe-892f-4a90c5234fb9 by vincentmele,
  submitted 2026-12-27 13:32 UTC, accepted 2026-12-27 13:34 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_montgomery_APstar.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 02:23 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_montgomery_APstar`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_montgomery_APstar

namespace GP2aLowerHalf

theorem montgomery_APstar (hM : HypothesisM) (θ B : ℝ) (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hB : max 1 (2 * θ) < B) : APStarB θ B := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_montgomery_APstar

end GP2aLowerHalf
