/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246o_zeta_inv`, Prove2Me theorem f3b0b1ff-4926-5139-b5d4-91e8244eb884
  https://prove2.me/theorems/f3b0b1ff-4926-5139-b5d4-91e8244eb884
Statement by vincentmele, published 2026-12-30 04:44 UTC.
Proof used: accepted submission cb8df900-8ccf-450e-99de-60e71a8bbcdb by vincentmele,
  submitted 2026-12-30 04:47 UTC, accepted 2026-12-30 04:48 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246o_zeta_inv.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 04:44 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246o_zeta_inv`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246o_zeta_inv

namespace LarsenShiftedCarmichael

theorem p246o_zeta_inv :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧
      ∀ s : ℂ, s ≠ 1 → 1 - c / Real.log (|s.im| + 2) ≤ s.re →
        riemannZeta s ≠ 0 ∧ ‖(riemannZeta s)⁻¹‖ ≤ K * (|s.im| + 2) ^ (3 / 2 : ℝ) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246o_zeta_inv

end LarsenShiftedCarmichael
