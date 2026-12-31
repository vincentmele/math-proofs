/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246d_hoeff`, Prove2Me theorem 2944e65f-7bf7-5984-a6de-282e0207ed05
  https://prove2.me/theorems/2944e65f-7bf7-5984-a6de-282e0207ed05
Statement by vincentmele, published 2026-12-30 01:41 UTC.
Proof used: accepted submission 6b3f86f0-e40c-4efd-ba6f-982af71cbb15 by vincentmele,
  submitted 2026-12-30 01:45 UTC, accepted 2026-12-30 01:46 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246d_hoeff.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 01:41 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246d_hoeff`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246d_hoeff

namespace LarsenShiftedCarmichael

open Classical in
theorem p246d_hoeff {ι : Type} (T : Finset ι) (γ : ℝ) (hγ : 0 ≤ γ) :
    (((T.powerset.filter fun S => (S.card : ℝ) < (1 / 2 - γ) * T.card).card : ℕ) : ℝ) ≤
      (2 : ℝ) ^ T.card * Real.exp (-2 * γ ^ 2 * T.card) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246d_hoeff

end LarsenShiftedCarmichael
