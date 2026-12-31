/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246o_mobius_bound`, Prove2Me theorem 342ddd0b-b518-5440-8498-b36702ca2e05
  https://prove2.me/theorems/342ddd0b-b518-5440-8498-b36702ca2e05
Statement by vincentmele, published 2026-12-30 03:50 UTC.
Proof used: accepted submission 0e3718e9-f602-4d4c-a492-da731433d236 by vincentmele,
  submitted 2026-12-30 04:55 UTC, accepted 2026-12-30 04:56 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246o_mobius_bound.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 03:50 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246o_mobius_bound`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246o_mobius_bound

namespace LarsenShiftedCarmichael

theorem p246o_mobius_bound :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧
      ∀ y : ℝ, 2 ≤ y →
        |∑ d ∈ Finset.Icc 1 ⌊y⌋₊, ((ArithmeticFunction.moebius d : ℤ) : ℝ)| ≤
          A * y * Real.exp (-c * Real.sqrt (Real.log y)) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246o_mobius_bound

end LarsenShiftedCarmichael
