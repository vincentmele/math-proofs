/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246s_chi_count`, Prove2Me theorem 0c036d9f-4155-535f-a701-90f1bc414d0b
  https://prove2.me/theorems/0c036d9f-4155-535f-a701-90f1bc414d0b
Statement by vincentmele, published 2026-12-29 23:13 UTC.
Proof used: accepted submission dee13681-950e-4351-be41-6b6d61fbfcef by vincentmele,
  submitted 2026-12-29 23:24 UTC, accepted 2026-12-29 23:25 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246s_chi_count.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 23:13 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246s_chi_count`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246s_chi_count

namespace LarsenShiftedCarmichael

theorem p246s_chi_count (v : ℤ) (hv : Squarefree v) (hv1 : v ≠ 1) (W : ℕ) (hW : 0 < W) (hWv : 8 * v ∣ (W : ℤ)) :
    ∃ C : ℝ, ∀ t : ℝ, 2 ≤ t →
      |∑ k ∈ Finset.Icc 0 ⌊t⌋₊, (if k.Prime ∧ Nat.Coprime k W then (jacobiSym v k : ℝ) else 0)| ≤
        C * t / Real.log t ^ 2 := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246s_chi_count

end LarsenShiftedCarmichael
