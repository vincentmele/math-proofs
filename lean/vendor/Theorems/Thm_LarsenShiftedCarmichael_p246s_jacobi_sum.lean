/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246s_jacobi_sum`, Prove2Me theorem 2219dcdd-27f4-56a1-beea-41a1b9283923
  https://prove2.me/theorems/2219dcdd-27f4-56a1-beea-41a1b9283923
Statement by vincentmele, published 2026-12-29 23:10 UTC.
Proof used: accepted submission 5b38aba7-2fb8-4b78-b79e-ed3d1913824c by vincentmele,
  submitted 2026-12-29 23:15 UTC, accepted 2026-12-29 23:17 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246s_jacobi_sum.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 23:10 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246s_jacobi_sum`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246s_jacobi_sum

namespace LarsenShiftedCarmichael

theorem p246s_jacobi_sum (v : ℤ) (hv : Squarefree v) (hv1 : v ≠ 1) (W : ℕ) (hW : 0 < W) (hWv : 8 * v ∣ (W : ℤ)) :
    ∑ a ∈ (Finset.range W).filter (fun a => Nat.Coprime a W), jacobiSym v a = 0 := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246s_jacobi_sum

end LarsenShiftedCarmichael
