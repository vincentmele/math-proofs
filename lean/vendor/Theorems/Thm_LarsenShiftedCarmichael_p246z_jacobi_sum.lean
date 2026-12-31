/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246z_jacobi_sum`, Prove2Me theorem ce1eb4f0-98fc-50c4-acb5-dd6f97fa3bba
  https://prove2.me/theorems/ce1eb4f0-98fc-50c4-acb5-dd6f97fa3bba
Statement by vincentmele, published 2026-12-30 02:19 UTC.
Proof used: accepted submission 6880de1c-ce8c-43df-a617-929da5376b46 by vincentmele,
  submitted 2026-12-30 02:19 UTC, accepted 2026-12-30 02:20 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246z_jacobi_sum.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 02:19 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246z_jacobi_sum`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246z_jacobi_sum

namespace LarsenShiftedCarmichael

theorem p246z_jacobi_sum (B B' : ℕ) (hB : Odd B) (hB' : Odd B') (hsB : Squarefree B) (hsB' : Squarefree B')
    (hne : B ≠ B') (N : ℕ) :
    |∑ n ∈ (Finset.range (N + 1)).filter Odd, (jacobiSym ((B * B' : ℕ) : ℤ) n : ℝ)| ≤ 4 * B * B' := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246z_jacobi_sum

end LarsenShiftedCarmichael
