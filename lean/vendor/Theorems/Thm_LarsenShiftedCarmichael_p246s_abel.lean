/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246s_abel`, Prove2Me theorem b5ff6a62-5c1b-5be3-b915-98021547a9e1
  https://prove2.me/theorems/b5ff6a62-5c1b-5be3-b915-98021547a9e1
Statement by vincentmele, published 2026-12-29 23:11 UTC.
Proof used: accepted submission 71c732ca-3e64-41b1-9b14-1f10c187be76 by vincentmele,
  submitted 2026-12-29 23:19 UTC, accepted 2026-12-29 23:20 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246s_abel.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 23:11 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246s_abel`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246s_abel

namespace LarsenShiftedCarmichael

theorem p246s_abel (c : ℕ → ℝ) (C : ℝ)
    (hc : ∀ t : ℝ, 2 ≤ t → |∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k| ≤ C * t / Real.log t ^ 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z₁ z₂ : ℝ, 2 ≤ z₁ → z₁ ≤ z₂ →
      |∑ k ∈ Finset.Ioc ⌊z₁⌋₊ ⌊z₂⌋₊, c k / k| ≤ K / Real.log z₁ := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246s_abel

end LarsenShiftedCarmichael
