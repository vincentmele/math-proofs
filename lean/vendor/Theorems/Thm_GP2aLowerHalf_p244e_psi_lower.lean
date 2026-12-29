/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.p244e_psi_lower`, Prove2Me theorem 82964e10-673d-591d-bd32-fce0295176ab
  https://prove2.me/theorems/82964e10-673d-591d-bd32-fce0295176ab
Statement by vincentmele, published 2026-12-27 12:57 UTC.
Proof used: accepted submission 48b767c3-8e0f-4218-a1bd-f34c1007af07 by vincentmele,
  submitted 2026-12-27 13:07 UTC, accepted 2026-12-27 13:09 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_p244e_psi_lower.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 12:57 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_p244e_psi_lower`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_p244e_psi_lower

namespace GP2aLowerHalf

theorem p244e_psi_lower (hM : HypothesisM) (θ : ℝ) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    ∃ Y₁ : ℝ, 2 ≤ Y₁ ∧ ∀ Y : ℝ, Y₁ ≤ Y → ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ Y ^ θ →
      Y / (2 * d) ≤ psiAP Y d 1 := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_p244e_psi_lower

end GP2aLowerHalf
