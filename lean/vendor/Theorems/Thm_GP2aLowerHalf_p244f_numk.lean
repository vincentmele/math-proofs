/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.p244f_numk`, Prove2Me theorem 4af7963f-55c1-5508-bafe-3ae6a3510dc4
  https://prove2.me/theorems/4af7963f-55c1-5508-bafe-3ae6a3510dc4
Statement by vincentmele, published 2026-12-27 13:00 UTC.
Proof used: accepted submission 35ee6a21-7baa-4a8c-a51f-953aee9f540d by vincentmele,
  submitted 2026-12-27 13:14 UTC, accepted 2026-12-27 13:17 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_p244f_numk.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 13:00 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_p244f_numk`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_p244f_numk

namespace GP2aLowerHalf

theorem p244f_numk (κ s N n' m : ℕ) (K : ℝ) (hκ : 1 ≤ κ) (hm : 1 ≤ m) (hn' : n' + s = N)
    (h4 : 4 * m ≤ n') (hρ : 4 * (s : ℝ) * m ≤ 0.18 * n') (hK : 0 ≤ K)
    (hKb : ((κ : ℝ) + 1) * K * (0.71 : ℝ) ^ κ ≤ 1 / 100) :
    ((1 - 2 * ((m : ℝ) / n')) ^ (N - n'))⁻¹ *
      (3 / 2 * (0.71 : ℝ) ^ κ * K * Real.sqrt (Real.pi / (6 * m))) ≤
        1 / (40 * ((κ : ℝ) + 1) * Real.sqrt m) := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_p244f_numk

end GP2aLowerHalf
