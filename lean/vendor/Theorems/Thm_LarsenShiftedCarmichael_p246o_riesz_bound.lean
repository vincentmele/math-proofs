/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246o_riesz_bound`, Prove2Me theorem 07a337cc-b5f2-5dac-a709-52a66c2171e3
  https://prove2.me/theorems/07a337cc-b5f2-5dac-a709-52a66c2171e3
Statement by vincentmele, published 2026-12-30 04:45 UTC.
Proof used: accepted submission f880e213-1521-402e-a437-dc904d1a26c9 by vincentmele,
  submitted 2026-12-30 04:50 UTC, accepted 2026-12-30 04:54 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246o_riesz_bound.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 04:45 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246o_riesz_bound`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246o_riesz_bound

namespace LarsenShiftedCarmichael

theorem p246o_riesz_bound :
    ∃ B b : ℝ, 0 < B ∧ 0 < b ∧
      ∀ x : ℝ, 2 ≤ x →
        |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * (x - n)| ≤
          B * x ^ 2 * Real.exp (-b * Real.sqrt (Real.log x)) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246o_riesz_bound

end LarsenShiftedCarmichael
