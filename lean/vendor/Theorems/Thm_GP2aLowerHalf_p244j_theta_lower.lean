/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.p244j_theta_lower`, Prove2Me theorem 3729a01a-86df-5e88-9dd3-8014ecf29d9c
  https://prove2.me/theorems/3729a01a-86df-5e88-9dd3-8014ecf29d9c
Statement by vincentmele, published 2026-12-27 13:27 UTC.
Proof used: accepted submission 8c2bd82c-08bc-4eaa-8fda-8dbd15d890b0 by vincentmele,
  submitted 2026-12-27 13:28 UTC, accepted 2026-12-27 13:31 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_p244j_theta_lower.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 13:27 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_p244j_theta_lower`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_p244j_theta_lower

namespace GP2aLowerHalf

theorem p244j_theta_lower (y w : ℝ) (hw : 5 ≤ w) (hy : 100000000 ≤ y * Real.exp (-w)) :
    w / 20 ≤ ∑ p ∈ (Finset.Ioc ⌊y * Real.exp (-w)⌋₊ ⌊y⌋₊).filter Nat.Prime, Real.log p / p := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_p244j_theta_lower

end GP2aLowerHalf
