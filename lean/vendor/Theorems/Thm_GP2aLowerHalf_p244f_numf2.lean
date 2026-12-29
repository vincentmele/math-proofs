/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.p244f_numf2`, Prove2Me theorem 27562e59-4923-5489-93ea-8a0b1d2e4de7
  https://prove2.me/theorems/27562e59-4923-5489-93ea-8a0b1d2e4de7
Statement by vincentmele, published 2026-12-27 12:59 UTC.
Proof used: accepted submission 16273d5f-bc7d-4539-ac64-39ee4c07c4fc by vincentmele,
  submitted 2026-12-27 13:14 UTC, accepted 2026-12-27 13:16 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_p244f_numf2.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 12:59 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_p244f_numf2`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_p244f_numf2

namespace GP2aLowerHalf

theorem p244f_numf2 (Y w ε : ℝ) (hY : 1 < Y) (hw : 1 / 2 < w) (hw1 : w < 1) (hε : 0 < ε)
    (hε2 : ε < 1 / 2) (κ R n' : ℕ) (D : ℝ) (hD : 0 < D) (hκR : κ ≤ R) (hR : 1 ≤ R)
    (hn : Y ^ (w - ε / 2) * R ≤ n') (h2 : 8 * (κ : ℝ) ≤ ε * R)
    (h3 : Real.log (10 * D * ((κ : ℝ) + 1) * Real.sqrt R) ≤ ε / 8 * R * Real.log Y) :
    Y ^ ((w - ε) * (R : ℝ)) ≤ ((n' : ℝ) / R) ^ (R - κ) / (10 * D * ((κ : ℝ) + 1) * Real.sqrt R) := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_p244f_numf2

end GP2aLowerHalf
