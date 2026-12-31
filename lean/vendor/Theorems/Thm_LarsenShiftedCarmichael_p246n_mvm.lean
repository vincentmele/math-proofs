/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246n_mvm`, Prove2Me theorem 00199f64-a7e2-5877-b0d2-5c2459bd6b47
  https://prove2.me/theorems/00199f64-a7e2-5877-b0d2-5c2459bd6b47
Statement by vincentmele, published 2026-12-30 04:17 UTC.
Proof used: accepted submission b6716e8b-1aa2-47fa-aa0a-5f68ee5cb759 by vincentmele,
  submitted 2026-12-30 04:35 UTC, accepted 2026-12-30 04:37 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246n_mvm.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 04:17 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246n_mvm`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246n_mvm

namespace LarsenShiftedCarmichael

theorem p246n_mvm (A c : ℝ) (hA : 0 < A) (hc : 0 < c)
    (hM : ∀ y : ℝ, 2 ≤ y → |∑ d ∈ Finset.Icc 1 ⌊y⌋₊, ((ArithmeticFunction.moebius d : ℤ) : ℝ)| ≤
      A * y * Real.exp (-c * Real.sqrt (Real.log y))) :
    ∃ A' c' : ℝ, 0 < A' ∧ 0 < c' ∧ ∀ y : ℝ, 2 ≤ y →
      |∑ d ∈ Finset.Icc 1 ⌊y⌋₊, ((ArithmeticFunction.moebius d : ℤ) : ℝ) / d| ≤
        A' * Real.exp (-c' * Real.sqrt (Real.log y)) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246n_mvm

end LarsenShiftedCarmichael
