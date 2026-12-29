/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.p244j_theta_upper`, Prove2Me theorem 63497858-5d96-5a1e-a9f3-ff8e6d37b57b
  https://prove2.me/theorems/63497858-5d96-5a1e-a9f3-ff8e6d37b57b
Statement by vincentmele, published 2026-12-27 13:27 UTC.
Proof used: accepted submission 92166bc0-34cb-4a94-933c-6652eb338942 by vincentmele,
  submitted 2026-12-27 13:28 UTC, accepted 2026-12-27 13:31 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_p244j_theta_upper.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 13:27 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_p244j_theta_upper`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_p244j_theta_upper

namespace GP2aLowerHalf

theorem p244j_theta_upper (y lam : ℝ) (hy : 2 ≤ y) (hl1 : 1 ≤ lam) (hl2 : lam ≤ Real.log y) :
    ∑ p ∈ (Finset.Ioc 0 ⌊y⌋₊).filter Nat.Prime,
        Real.log p / p * Real.exp (lam * Real.log p / Real.log y) ≤
      8 * Real.exp lam * Real.log y / lam := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_p244j_theta_upper

end GP2aLowerHalf
