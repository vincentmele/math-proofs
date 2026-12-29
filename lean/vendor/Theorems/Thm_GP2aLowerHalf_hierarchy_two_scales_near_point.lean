/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.hierarchy_two_scales_near_point`, Prove2Me theorem 56799af9-f559-59c5-9b30-76ad811458cc
  https://prove2.me/theorems/56799af9-f559-59c5-9b30-76ad811458cc
Statement by vincentmele, published 2026-12-27 02:28 UTC.
Proof used: accepted submission 63e77489-b20f-474d-8579-1c7847b812b5 by vincentmele,
  submitted 2026-12-27 14:10 UTC, accepted 2026-12-27 14:15 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_hierarchy_two_scales_near_point.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 02:28 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_hierarchy_two_scales_near_point`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_hierarchy_two_scales_near_point

namespace GP2aLowerHalf

theorem hierarchy_two_scales_near_point (hGRH : ABCarmichael.GRHStatement) (θ : ℝ) (hθ₀ : 1 / 2 < θ)
    (hθ₁ : θ < 1) (hAP : APStar θ)
    (ν₀ : ℝ) (hν₀ : ν₀ ∈ Set.Ioc (1 / (1 + 2 * θ)) (1 / (2 * θ))) (ε : ℝ) (hε : 0 < ε) :
    ∃ a b : ℝ, a < ν₀ ∧ ν₀ < b ∧ ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ k : ℕ, nu k x ∈ Set.Ioo a b →
      x ^ (cTheta θ (nu k x) - ε) ≤ carmichaelCount k x := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_hierarchy_two_scales_near_point

end GP2aLowerHalf
