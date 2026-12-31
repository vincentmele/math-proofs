/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246j_sqmult_no_prime`, Prove2Me theorem e44e7ff7-8015-566f-88dd-b7cabadad58b
  https://prove2.me/theorems/e44e7ff7-8015-566f-88dd-b7cabadad58b
Statement by vincentmele, published 2026-12-30 18:17 UTC.
Proof used: accepted submission 5138661b-8619-4dfd-9f37-0cc5f776d70a by vincentmele,
  submitted 2026-12-30 18:26 UTC, accepted 2026-12-30 18:27 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246j_sqmult_no_prime.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 18:17 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246j_sqmult_no_prime`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelSq
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246j_sqmult_no_prime

namespace LarsenShiftedCarmichael

theorem p246j_sqmult_no_prime (s : ℤ) (hs : Odd s) (r : ℕ) (hr : r.Prime) :
    ¬ SquareMultiplier 1 (-3 * s ^ 2) r := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246j_sqmult_no_prime

end LarsenShiftedCarmichael
