/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.p244d_numf`, Prove2Me theorem 84f43a06-2356-5c22-8aa0-b04eb3a8c6c8
  https://prove2.me/theorems/84f43a06-2356-5c22-8aa0-b04eb3a8c6c8
Statement by vincentmele, published 2026-12-27 01:03 UTC.
Proof used: accepted submission df87d867-ee27-432a-b5dc-ff81131ef028 by vincentmele,
  submitted 2026-12-27 01:38 UTC, accepted 2026-12-27 01:42 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_p244d_numf.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 01:03 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_p244d_numf`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_p244d_numf

namespace GP2aLowerHalf

theorem p244d_numf (Y B ε : ℝ) (hY : 1 < Y) (hB : 2 < B) (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (κ R m n' : ℕ) (D φ : ℝ) (hφ : 0 < φ) (hφD : φ ≤ D) (hκR : κ ≤ R) (hm : 1 ≤ m) (hmR : m ≤ R)
    (hn : Y ^ (1 - 1 / B - ε / 2) * R ≤ n') (h2 : 8 * (κ : ℝ) ≤ ε * R)
    (h3 : Real.log (10 * D * ((κ : ℝ) + 1) * Real.sqrt R) ≤ ε / 8 * R * Real.log Y) :
    Y ^ ((1 - 1 / B - ε) * (R : ℝ)) ≤
      1 / (10 * φ * ((κ : ℝ) + 1) * Real.sqrt m) * 2 ^ κ * (((m : ℝ) / n')⁻¹) ^ (R - κ) := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_p244d_numf

end GP2aLowerHalf
