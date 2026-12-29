/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.p244g_agp`, Prove2Me theorem db168f2e-aaab-529a-92a8-b41f22177a07
  https://prove2.me/theorems/db168f2e-aaab-529a-92a8-b41f22177a07
Statement by vincentmele, published 2026-12-27 13:01 UTC.
Proof used: accepted submission 3fa565a9-9807-4761-83b5-09cb59acdd55 by vincentmele,
  submitted 2026-12-27 13:32 UTC, accepted 2026-12-27 13:34 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_p244g_agp.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 13:01 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_p244g_agp`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_p244g_agp

namespace GP2aLowerHalf

theorem p244g_agp (θ B ε : ℝ) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hB : 1 < B) (hAP : APStarB θ B)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → ∃ h : ℕ, 1 ≤ h ∧ (h : ℝ) ≤ Y ^ (1 - θ * (1 - ε)) ∧ ∃ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ Real.sqrt Y < p ∧ (p : ℝ) ≤ Y ∧ (p - 1) ∣ h * lcmUpTo (Real.log Y ^ B)) ∧
      Y ^ (θ * (1 - 1 / B) - 3 * ε) ≤ P.card := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_p244g_agp

end GP2aLowerHalf
