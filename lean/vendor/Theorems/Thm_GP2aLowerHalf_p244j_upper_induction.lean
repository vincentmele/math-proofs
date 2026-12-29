/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.p244j_upper_induction`, Prove2Me theorem 6c6ce99f-281d-50cc-b246-f4df24b5b19d
  https://prove2.me/theorems/6c6ce99f-281d-50cc-b246-f4df24b5b19d
Statement by vincentmele, published 2026-12-27 13:28 UTC.
Proof used: accepted submission 497b0679-7e56-407d-86e0-7c274f1f2d4a by vincentmele,
  submitted 2026-12-27 13:33 UTC, accepted 2026-12-27 13:37 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_p244j_upper_induction.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 13:28 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_p244j_upper_induction`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_p244j_upper_induction

namespace GP2aLowerHalf

theorem p244j_upper_induction (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ u₀ y₀ : ℝ, 1 ≤ u₀ ∧ ∀ y t : ℝ, y₀ ≤ y → 1 ≤ t → Real.log t / Real.log y ≤ y ^ ρ →
      (PsiSmooth t y : ℝ) ≤ t * Real.exp (u₀ * Real.log u₀) *
        Real.exp (-(Real.log t / Real.log y * Real.log (Real.log t / Real.log y))) := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_p244j_upper_induction

end GP2aLowerHalf
