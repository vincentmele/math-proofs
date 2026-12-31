/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246u_sing`, Prove2Me theorem fdc5ed3f-c71a-5d65-8c77-c8d7cfa93932
  https://prove2.me/theorems/fdc5ed3f-c71a-5d65-8c77-c8d7cfa93932
Statement by vincentmele, published 2026-12-30 02:13 UTC.
Proof used: accepted submission 6f2a69e6-a055-4b61-bc6b-169f5abe7c9e by vincentmele,
  submitted 2026-12-30 02:26 UTC, accepted 2026-12-30 02:27 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246u_sing.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 02:13 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246u_sing`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246u_sing

namespace LarsenShiftedCarmichael

theorem p246u_sing :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
      ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), (1 + 1 / ((p : ℝ) - 2)) ≤ C * Real.log (Real.log n) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246u_sing

end LarsenShiftedCarmichael
