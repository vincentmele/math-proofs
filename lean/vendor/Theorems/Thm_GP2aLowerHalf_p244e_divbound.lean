/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.p244e_divbound`, Prove2Me theorem e4cbba3b-dca9-5e58-9c83-044c259ba7e7
  https://prove2.me/theorems/e4cbba3b-dca9-5e58-9c83-044c259ba7e7
Statement by vincentmele, published 2026-12-27 12:57 UTC.
Proof used: accepted submission abd98d1f-1c39-4ace-adfc-fa017d421ac4 by vincentmele,
  submitted 2026-12-27 13:07 UTC, accepted 2026-12-27 13:09 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_p244e_divbound.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 12:57 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_p244e_divbound`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_p244e_divbound

namespace GP2aLowerHalf

theorem p244e_divbound (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ((n.divisors.card : ℕ) : ℝ) ≤ C * (n : ℝ) ^ η := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_p244e_divbound

end GP2aLowerHalf
