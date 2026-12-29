/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.central_binomial_lower`, Prove2Me theorem afde1476-ed80-5a41-a45a-4fbf786c5eff
  https://prove2.me/theorems/afde1476-ed80-5a41-a45a-4fbf786c5eff
Statement by vincentmele, published 2026-12-26 21:04 UTC.
Proof used: accepted submission 82b0968c-f566-4677-86c8-b9fd4cfd3381 by vincentmele,
  submitted 2026-12-27 01:22 UTC, accepted 2026-12-27 01:25 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_central_binomial_lower.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-26 21:04 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_central_binomial_lower`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_central_binomial_lower

namespace GP2aLowerHalf

theorem central_binomial_lower (k : ℕ) :
    (2 : ℝ) ^ k / ((k : ℝ) + 1) ≤ (k.choose (k / 2) : ℝ) := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_central_binomial_lower

end GP2aLowerHalf
