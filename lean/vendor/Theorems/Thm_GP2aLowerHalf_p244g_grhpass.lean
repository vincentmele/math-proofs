/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.p244g_grhpass`, Prove2Me theorem 409e59a2-48eb-54de-ada6-570f36c78f24
  https://prove2.me/theorems/409e59a2-48eb-54de-ada6-570f36c78f24
Statement by vincentmele, published 2026-12-27 13:03 UTC.
Proof used: accepted submission a7c6b0a3-6011-4e06-bee0-e01299d6a1de by vincentmele,
  submitted 2026-12-27 13:34 UTC, accepted 2026-12-27 13:36 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_p244g_grhpass.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 13:03 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_p244g_grhpass`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_p244g_grhpass

namespace GP2aLowerHalf

theorem p244g_grhpass (hGRH : ABCarmichael.GRHStatement) (θ b₁ b₂ ε : ℝ) (hθ₀ : 0 < θ)
    (hθ₁ : θ < 1 / 2) (hb₁ : 1 < b₁) (hb₁₂ : b₁ ≤ b₂) (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → ∀ y : ℝ, 1 ≤ y →
      b₁ ≤ Real.log y / Real.log (Real.log (Y ^ θ)) → Real.log y / Real.log (Real.log (Y ^ θ)) ≤ b₂ →
      ∃ h : ℕ, 1 ≤ h ∧ (h : ℝ) ≤ Y ^ (1 - θ * (1 - ε)) ∧ ∃ P : Finset ℕ,
        (∀ p ∈ P, p.Prime ∧ 0.55 * Y < p ∧ (p : ℝ) ≤ Y ∧ (p - 1) ∣ h * lcmUpTo y) ∧
        Y ^ (θ * (1 - 1 / (Real.log y / Real.log (Real.log (Y ^ θ))) - 3 * ε)) ≤ P.card := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_p244g_grhpass

end GP2aLowerHalf
