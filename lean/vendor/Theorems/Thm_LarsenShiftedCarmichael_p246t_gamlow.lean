/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246t_gamlow`, Prove2Me theorem ade22803-5e3a-5200-b5c1-e7c3f76f9cfa
  https://prove2.me/theorems/ade22803-5e3a-5200-b5c1-e7c3f76f9cfa
Statement by vincentmele, published 2026-12-30 10:21 UTC.
Proof used: accepted submission b4380705-26f2-4499-9456-334119f9240a by vincentmele,
  submitted 2026-12-30 10:31 UTC, accepted 2026-12-30 10:32 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246t_gamlow.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 10:21 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246t_gamlow`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246t_gamlow

namespace LarsenShiftedCarmichael

theorem p246t_gamlow :
    (∀ x y : ℝ, 1 ≤ x → x ≤ 3 / 2 → 1 / 2 ≤ |y| →
      Real.pi * (1 / 4 + y ^ 2) / Real.cosh (Real.pi * y) ≤
        ‖Complex.Gamma ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 * (9 / 4 + y ^ 2) ^ (3 / 2 - x) *
          Real.exp (6 * (3 / 2 - x) / y ^ 2)) ∧
    (∀ x y : ℝ, 5 / 4 ≤ x → x ≤ 3 / 2 → |y| ≤ 1 / 2 →
      1 / 400 ≤ ‖Complex.Gamma ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246t_gamlow

end LarsenShiftedCarmichael
