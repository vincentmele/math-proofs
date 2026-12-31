/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.prop_5_2_no_single_prime`, Prove2Me theorem 01a797b0-a07a-56a4-859c-f1788f2549b9
  https://prove2.me/theorems/01a797b0-a07a-56a4-859c-f1788f2549b9
Statement by vincentmele, published 2026-12-27 17:51 UTC.
Proof used: accepted submission 6bad5a7f-6ad1-4580-84c4-92c8d4d6ef4c by vincentmele,
  submitted 2026-12-28 01:23 UTC, accepted 2026-12-28 01:24 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_prop_5_2_no_single_prime.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 17:51 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_prop_5_2_no_single_prime`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_prop_5_2_no_single_prime

namespace LarsenShiftedCarmichael

theorem prop_5_2_no_single_prime (r : ℕ) (hr : r.Prime) : ¬ AdmissibleMultiplier 1 (-1) r := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_prop_5_2_no_single_prime

end LarsenShiftedCarmichael
