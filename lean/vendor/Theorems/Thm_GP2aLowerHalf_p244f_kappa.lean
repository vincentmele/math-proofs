/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.p244f_kappa`, Prove2Me theorem dc8240fa-ba2e-50cb-b830-63d1c41f4050
  https://prove2.me/theorems/dc8240fa-ba2e-50cb-b830-63d1c41f4050
Statement by vincentmele, published 2026-12-27 12:59 UTC.
Proof used: accepted submission bf4b8c87-cbff-4246-a539-22dc24d8fdf1 by vincentmele,
  submitted 2026-12-27 13:12 UTC, accepted 2026-12-27 13:15 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_p244f_kappa.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 12:59 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_p244f_kappa`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_p244f_kappa

namespace GP2aLowerHalf

theorem p244f_kappa (Y η : ℝ) (N : ℕ) :
    35 ≤ ctrlKappa Y η N ∧
      ((ctrlKappa Y η N : ℝ) + 1) * ctrlK Y η N * (0.71 : ℝ) ^ ctrlKappa Y η N ≤ 1 / 100 := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_p244f_kappa

end GP2aLowerHalf
