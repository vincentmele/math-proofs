/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.p244f_omega`, Prove2Me theorem fea372d1-c7c5-5cf2-befb-75ce9b25c737
  https://prove2.me/theorems/fea372d1-c7c5-5cf2-befb-75ce9b25c737
Statement by vincentmele, published 2026-12-27 13:00 UTC.
Proof used: accepted submission 4038c054-e02c-46c6-a453-c9a4531f7383 by vincentmele,
  submitted 2026-12-27 13:15 UTC, accepted 2026-12-27 13:17 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_p244f_omega.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 13:00 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_p244f_omega`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_p244f_omega

namespace GP2aLowerHalf

theorem p244f_omega (Y : ℝ) (hY : 1 < Y) (M : ℕ) (hM : 1 ≤ M) :
    (M.primeFactors.filter (fun q : ℕ => Real.sqrt Y < q)).card ≤ ctrlOmega0 Y M := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_p244f_omega

end GP2aLowerHalf
