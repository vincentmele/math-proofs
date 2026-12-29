/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.p244e_psmooth_upper`, Prove2Me theorem 26a56f4b-204e-51f0-8605-18a351a3ab11
  https://prove2.me/theorems/26a56f4b-204e-51f0-8605-18a351a3ab11
Statement by vincentmele, published 2026-12-27 12:58 UTC.
Proof used: accepted submission 93654bad-33f8-445c-b71b-4f484996d87d by vincentmele,
  submitted 2026-12-27 13:09 UTC, accepted 2026-12-27 13:14 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_p244e_psmooth_upper.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 12:58 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_p244e_psmooth_upper`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_p244e_psmooth_upper

namespace GP2aLowerHalf

theorem p244e_psmooth_upper (b₁ b₂ δ : ℝ) (hb₁ : 1 < b₁) (hb₂ : b₁ ≤ b₂) (hδ : 0 < δ) :
    ∃ M : ℝ, ∀ x y : ℝ, M ≤ x → Real.log x ^ b₁ ≤ y → y ≤ Real.log x ^ b₂ →
      (PsiSmooth x y : ℝ) ≤ x * Real.exp (-((1 - δ) * (Real.log x / Real.log y) *
        Real.log (Real.log x / Real.log y))) := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_p244e_psmooth_upper

end GP2aLowerHalf
