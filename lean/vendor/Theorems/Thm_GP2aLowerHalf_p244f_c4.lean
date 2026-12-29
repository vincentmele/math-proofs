/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.p244f_c4`, Prove2Me theorem 120dfc86-32b2-5e6d-8fda-76a62bf34664
  https://prove2.me/theorems/120dfc86-32b2-5e6d-8fda-76a62bf34664
Statement by vincentmele, published 2026-12-27 12:58 UTC.
Proof used: accepted submission 4c453c58-c775-4e9b-824a-8ea71f082e41 by vincentmele,
  submitted 2026-12-27 13:10 UTC, accepted 2026-12-27 13:11 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_p244f_c4.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 12:58 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_p244f_c4`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_p244f_c4

namespace GP2aLowerHalf

theorem p244f_c4 (κ m R : ℕ) (η D : ℝ) (hη0 : 0 < η) (hη4 : η ≤ 1 / 4) (hD : 0 < D) (hm : 1 ≤ m)
    (hmR : m + κ / 2 = R) (hκR : 2 * κ ≤ R)
    (hC4 : Real.log (40 * Real.exp 2 * ((κ : ℝ) + 1)) + Real.log D + 1 / 2 * Real.log R ≤
      (3 / 4 * R - (κ : ℝ) / 2 - 1) * (Real.log (1 / η) - Real.log 3)) :
    40 * Real.exp 2 * ((κ : ℝ) + 1) * Real.sqrt m * D * (3 * η) ^ ((m : ℤ) - ⌈(κ : ℝ) / 2⌉) ≤ 1 := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_p244f_c4

end GP2aLowerHalf
