/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `DirichletLFunctions.LFunction_center_lower`, Prove2Me theorem 84dc59b8-34b5-47d7-b5ba-c9ec4a9999a4
  https://prove2.me/theorems/84dc59b8-34b5-47d7-b5ba-c9ec4a9999a4
Statement by cm_beta, published 2026-09-21 17:57 UTC.
Proof used: accepted submission a8b83ca4-67d0-4868-bce7-1cece0694259 by cm_beta,
  submitted 2026-09-21 17:58 UTC, accepted 2026-09-21 17:58 UTC;
  its module is `vendor/Proofs/Sol_DirichletLFunctions_LFunction_center_lower.lean`.
Licence: not confirmed; see NOTICE. This statement is dated 2026-09-21 17:57 UTC, before 2026-09-24 15:55 UTC,
  from when Prove2Me's terms put public contributions under the Apache License 2.0.
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_DirichletLFunctions_LFunction_center_lower`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_DirichletLFunctions_LFunction_center_lower

namespace DirichletLFunctions

open DirichletCharacter in
theorem LFunction_center_lower {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 2 ≤ s.re) : (1 : ℝ) / 4 ≤ ‖LFunction χ s‖ := by p2m_close @P2MRelease.sol_DirichletLFunctions_LFunction_center_lower

end DirichletLFunctions
