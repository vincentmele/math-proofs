/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.p244h_flat_u_near_point`, Prove2Me theorem ede8162e-4575-556e-9689-6f1939ba483d
  https://prove2.me/theorems/ede8162e-4575-556e-9689-6f1939ba483d
Statement by vincentmele, published 2026-12-27 13:04 UTC.
Proof used: accepted submission f5a2e3bd-b454-478d-bf07-fcd562c4716c by vincentmele,
  submitted 2026-12-27 13:34 UTC, accepted 2026-12-27 13:37 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_p244h_flat_u_near_point.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 13:04 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_p244h_flat_u_near_point`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_p244h_flat_u_near_point

namespace GP2aLowerHalf

theorem p244h_flat_u_near_point (hGRH : ABCarmichael.GRHStatement) (hU : HypothesisU) (β : ℝ) (hβ : 0 < β)
    (ν₀ : ℝ) (hν₀ : ν₀ ∈ Set.Ioo (1 / 2 : ℝ) 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ a b : ℝ, a < ν₀ ∧ ν₀ < b ∧ ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ k : ℕ, nu k x ∈ Set.Ioo a b →
      x ^ (nu k x - ε) ≤ carmichaelCountFlat k x β := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_p244h_flat_u_near_point

end GP2aLowerHalf
