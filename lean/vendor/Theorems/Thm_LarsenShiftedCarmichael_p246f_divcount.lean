/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246f_divcount`, Prove2Me theorem 7c8ffc61-b5ce-5cba-8c13-322f89113482
  https://prove2.me/theorems/7c8ffc61-b5ce-5cba-8c13-322f89113482
Statement by vincentmele, published 2026-12-30 04:57 UTC.
Proof used: accepted submission e57cdb91-71df-4dd8-ad2d-20d9a7635550 by vincentmele,
  submitted 2026-12-30 05:12 UTC, accepted 2026-12-30 05:13 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246f_divcount.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 04:57 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246f_divcount`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246f_divcount

namespace LarsenShiftedCarmichael

theorem p246f_divcount (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) (w : ℕ) (hw : 1 ≤ w) (hwQ : w ≤ Q.card) :
    ((Q.card : ℝ) / w) ^ w ≤
      (((Nat.divisors (∏ q ∈ Q, q)).filter fun d => d.primeFactors.card = w).card : ℝ) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246f_divcount

end LarsenShiftedCarmichael
