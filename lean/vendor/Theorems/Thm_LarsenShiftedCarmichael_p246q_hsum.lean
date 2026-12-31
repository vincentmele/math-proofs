/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246q_hsum`, Prove2Me theorem 0c044bd0-f343-5211-80ee-e5ac06c88f18
  https://prove2.me/theorems/0c044bd0-f343-5211-80ee-e5ac06c88f18
Statement by vincentmele, published 2026-12-29 21:41 UTC.
Proof used: accepted submission c8daf9cf-fd19-4e6c-95db-54ff49d4c2b1 by vincentmele,
  submitted 2026-12-29 21:43 UTC, accepted 2026-12-29 21:45 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246q_hsum.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 21:41 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246q_hsum`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246q_hsum

namespace LarsenShiftedCarmichael

theorem p246q_hsum : ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M →
    ∑ m ∈ Finset.Icc 1 M, (∏ p ∈ m.primeFactors.filter (fun p => 2 < p), (1 - 2 / (p : ℝ))⁻¹) / m ≤
      C * (1 + Real.log M) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246q_hsum

end LarsenShiftedCarmichael
