/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.p244g_asym`, Prove2Me theorem 84343cb7-38bc-5ddf-a168-9de906ecf2c1
  https://prove2.me/theorems/84343cb7-38bc-5ddf-a168-9de906ecf2c1
Statement by vincentmele, published 2026-12-27 13:01 UTC.
Proof used: accepted submission dc7d9e6e-9884-4bf2-902c-fb1a7ec5e40e by vincentmele,
  submitted 2026-12-27 13:17 UTC, accepted 2026-12-27 13:18 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_p244g_asym.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 13:01 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_p244g_asym`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_p244g_asym

namespace GP2aLowerHalf

theorem p244g_asym :
    (∀ K p q : ℝ, p < q → ∃ T : ℝ, 1 ≤ T ∧ ∀ t : ℝ, T ≤ t → K * t ^ p ≤ t ^ q) ∧
    (∀ K q : ℝ, 0 < q → ∃ T : ℝ, 1 ≤ T ∧ ∀ t : ℝ, T ≤ t → K * Real.log t ≤ t ^ q) ∧
    (∀ K p c : ℝ, 0 < c → ∃ T : ℝ, 1 ≤ T ∧ ∀ t : ℝ, T ≤ t → K * t ^ p ≤ Real.exp (c * t)) := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_p244g_asym

end GP2aLowerHalf
