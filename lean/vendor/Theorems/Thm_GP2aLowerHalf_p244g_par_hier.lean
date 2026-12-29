/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.p244g_par_hier`, Prove2Me theorem 8e1e4d12-cf55-569a-9df3-73591d74b2c6
  https://prove2.me/theorems/8e1e4d12-cf55-569a-9df3-73591d74b2c6
Statement by vincentmele, published 2026-12-27 13:04 UTC.
Proof used: accepted submission fd80f0b8-93a2-48c6-abfc-dd7638e552ed by vincentmele,
  submitted 2026-12-27 13:19 UTC, accepted 2026-12-27 13:21 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_p244g_par_hier.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 13:04 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_p244g_par_hier`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_p244g_par_hier

namespace GP2aLowerHalf

theorem p244g_par_hier (θ : ℝ) (hθ₀ : 1 / 2 < θ) (hθ₁ : θ < 1) (ν₀ : ℝ)
    (hν₀ : ν₀ ∈ Set.Ioc (1 / (1 + 2 * θ)) (1 / (2 * θ))) (ε : ℝ) (hε : 0 < ε) :
    ∃ a b μ ν' B₁ B₂ : ℝ, 0 < a ∧ a < ν₀ ∧ ν₀ < b ∧ b < 1 ∧ 2 < B₂ ∧ 1 / 2 < θ * (1 - 1 / B₂) ∧
      0 < μ ∧ μ < 1 ∧ 1 - a < μ ∧ μ * (1 - 1 / B₂) < ν' ∧ ν' < a ∧ ν' + μ / B₂ < 1 ∧
      μ / B₂ < 1 - b ∧ 1 < B₁ ∧ B₁ * (1 - a) < μ ∧
      θ + 1 / 2 - 1 / (2 * b) - ε / 2 < θ * (1 - 1 / B₁) := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_p244g_par_hier

end GP2aLowerHalf
