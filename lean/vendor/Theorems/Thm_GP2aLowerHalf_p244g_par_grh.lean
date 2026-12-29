/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.p244g_par_grh`, Prove2Me theorem ff540c81-f96b-5ad0-9d06-c26eafcab67d
  https://prove2.me/theorems/ff540c81-f96b-5ad0-9d06-c26eafcab67d
Statement by vincentmele, published 2026-12-27 13:03 UTC.
Proof used: accepted submission 64d29e90-472a-4c10-af2e-cca1e79ab3e4 by vincentmele,
  submitted 2026-12-27 13:18 UTC, accepted 2026-12-27 13:20 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_p244g_par_grh.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 13:03 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_p244g_par_grh`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_p244g_par_grh

namespace GP2aLowerHalf

theorem p244g_par_grh (ν₀ : ℝ) (hν₀ : ν₀ ∈ Set.Ioo (1 / 2) 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ a b μ s ν' θ ε' : ℝ, 0 < a ∧ a < ν₀ ∧ ν₀ < b ∧ b < 1 ∧ 0 < μ ∧ 1 - a < μ ∧ μ < s ∧ s < ν' ∧
      ν' < a ∧ 3 / 4 * ν' < s ∧ 0 < θ ∧ θ < 1 / 2 ∧ 0 < ε' ∧ ε' < 1 ∧
      0 < θ * (1 - (1 - a) / μ - 3 * ε') ∧ 1 - 1 / (2 * b) - ε < θ * (1 - (1 - a) / μ - 3 * ε') := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_p244g_par_grh

end GP2aLowerHalf
