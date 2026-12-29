/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.one_scale_level`, Prove2Me theorem 19c94f41-dfef-549a-bec1-c2ddb503c490
  https://prove2.me/theorems/19c94f41-dfef-549a-bec1-c2ddb503c490
Statement by vincentmele, published 2026-12-27 02:24 UTC.
Proof used: accepted submission 06ff263f-c802-40a8-9d09-848137751664 by vincentmele,
  submitted 2026-12-27 13:55 UTC, accepted 2026-12-27 13:59 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_one_scale_level.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 02:24 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_one_scale_level`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_one_scale_level

namespace GP2aLowerHalf

theorem one_scale_level (hGRH : ABCarmichael.GRHStatement) (θ B : ℝ) (hθ₀ : 1 / 2 < θ) (hθ₁ : θ < 1)
    (hB : 1 < B) (hθB : 1 / 2 < θ * (1 - 1 / B)) (hAP : APStarB θ B)
    (I : Set ℝ) (hI : IsCompact I) (hIsub : I ⊆ Set.Ioo (1 - 1 / B) 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x → ∀ k : ℕ, nu k x ∈ I →
      x ^ (θ * (1 - 1 / B) - ε) ≤ carmichaelCount k x := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_one_scale_level

end GP2aLowerHalf
