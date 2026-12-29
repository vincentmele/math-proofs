/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.p244g_par_below`, Prove2Me theorem 47422fb5-3565-5b8d-bf8a-c3dbc37e16a1
  https://prove2.me/theorems/47422fb5-3565-5b8d-bf8a-c3dbc37e16a1
Statement by vincentmele, published 2026-12-27 13:03 UTC.
Proof used: accepted submission 4808df5a-fa07-44df-b740-457a5cdc0d85 by vincentmele,
  submitted 2026-12-27 13:17 UTC, accepted 2026-12-27 13:19 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_p244g_par_below.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 13:03 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_p244g_par_below`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_p244g_par_below

namespace GP2aLowerHalf

theorem p244g_par_below (ν₀ : ℝ) (hν₀ : ν₀ ∈ Set.Ioc (1 / 3) (1 / 2)) (ε : ℝ) (hε : 0 < ε) :
    ∃ a b μ ν' B₁ B₂ : ℝ, 0 < a ∧ a < ν₀ ∧ ν₀ < b ∧ b < 1 ∧ 2 < B₂ ∧ 0 < μ ∧ μ < 1 ∧ 1 - a < μ ∧
      μ * (1 - 1 / B₂) < ν' ∧ ν' < a ∧ ν' + μ / B₂ < 1 ∧ μ / B₂ < 1 - b ∧ 1 < B₁ ∧
      B₁ * (1 - a) < μ ∧ (3 * b - 1) / (2 * b) - ε / 2 < 1 - 1 / B₁ := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_p244g_par_below

end GP2aLowerHalf
