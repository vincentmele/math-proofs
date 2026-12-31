/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246r_count`, Prove2Me theorem eee06e2a-54d0-5a3f-8b8e-a3b8770351d4
  https://prove2.me/theorems/eee06e2a-54d0-5a3f-8b8e-a3b8770351d4
Statement by vincentmele, published 2026-12-30 00:44 UTC.
Proof used: accepted submission 5aa6cdde-796d-4ada-9017-dc0dacfbb3ae by vincentmele,
  submitted 2026-12-30 01:01 UTC, accepted 2026-12-30 01:03 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246r_count.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 00:44 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246r_count`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246r_count

namespace LarsenShiftedCarmichael

theorem p246r_count {α : Type*} [DecidableEq α] (s : Finset α) (m : ℕ) :
    ((s.powerset.filter fun T => T.card ≤ m).card : ℝ) ≤ ((s.card : ℝ) + 1) ^ m := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246r_count

end LarsenShiftedCarmichael
