/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.p244d_numk`, Prove2Me theorem adfa61e2-625e-534f-8ce7-1028fd87dfb1
  https://prove2.me/theorems/adfa61e2-625e-534f-8ce7-1028fd87dfb1
Statement by vincentmele, published 2026-12-27 01:05 UTC.
Proof used: accepted submission c4b4d2a8-3121-4d6a-8e5d-f993f09bd3e7 by vincentmele,
  submitted 2026-12-27 01:42 UTC, accepted 2026-12-27 01:46 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_p244d_numk.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 01:05 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_p244d_numk`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_p244d_numk

namespace GP2aLowerHalf

theorem p244d_numk (κ N n' m : ℕ) (K : ℝ) (hκ : 1 ≤ κ) (hm : 1 ≤ m) (hn' : n' + 3 * κ = N)
    (h4 : 4 * m ≤ n') (hρ : 12 * (κ : ℝ) * m ≤ 0.18 * n') (hK : 0 ≤ K)
    (hKb : ((κ : ℝ) + 1) * K * (0.71 : ℝ) ^ κ ≤ 1 / 100) :
    ((1 - 2 * ((m : ℝ) / n')) ^ (N - n'))⁻¹ *
      (3 / 2 * (0.71 : ℝ) ^ κ * K * Real.sqrt (Real.pi / (6 * m))) ≤
        1 / (40 * ((κ : ℝ) + 1) * Real.sqrt m) := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_p244d_numk

end GP2aLowerHalf
