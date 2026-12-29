/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.hierarchy_one_scale_near_point`, Prove2Me theorem bdf5a6e1-4721-502c-8195-6a868acfbce5
  https://prove2.me/theorems/bdf5a6e1-4721-502c-8195-6a868acfbce5
Statement by vincentmele, published 2026-12-27 02:28 UTC.
Proof used: accepted submission 690419b8-fe36-425c-890a-239235c3b3eb by vincentmele,
  submitted 2026-12-27 13:59 UTC, accepted 2026-12-27 14:02 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_hierarchy_one_scale_near_point.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 02:28 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_hierarchy_one_scale_near_point`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_hierarchy_one_scale_near_point

namespace GP2aLowerHalf

theorem hierarchy_one_scale_near_point (hGRH : ABCarmichael.GRHStatement) (θ : ℝ) (hθ₀ : 1 / 2 < θ)
    (hθ₁ : θ < 1) (hAP : ∀ B : ℝ, 2 * θ < B → APStarB θ B)
    (ν₀ : ℝ) (hν₀ : ν₀ ∈ Set.Ioo (1 / (2 * θ)) 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ a b : ℝ, a < ν₀ ∧ ν₀ < b ∧ ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ k : ℕ, nu k x ∈ Set.Ioo a b →
      x ^ (θ * nu k x - ε) ≤ carmichaelCount k x := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_hierarchy_one_scale_near_point

end GP2aLowerHalf
