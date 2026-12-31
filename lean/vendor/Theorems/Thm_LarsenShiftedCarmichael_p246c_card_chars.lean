/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246c_card_chars`, Prove2Me theorem 91fa1698-c2af-5a20-9a00-9fd299eca6cc
  https://prove2.me/theorems/91fa1698-c2af-5a20-9a00-9fd299eca6cc
Statement by vincentmele, published 2026-12-28 01:07 UTC.
Proof used: accepted submission 6a72927d-56b0-44d1-92ff-e3b555db09b9 by vincentmele,
  submitted 2026-12-28 01:11 UTC, accepted 2026-12-28 01:12 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246c_card_chars.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-28 01:07 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246c_card_chars`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246c_card_chars

namespace LarsenShiftedCarmichael

theorem p246c_card_chars (T q : ℕ) (hq : Odd q) :
    (chars2T T q).card ≤ 2 ^ (T * q.primeFactors.card) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246c_card_chars

end LarsenShiftedCarmichael
