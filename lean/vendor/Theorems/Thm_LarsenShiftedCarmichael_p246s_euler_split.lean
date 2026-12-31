/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246s_euler_split`, Prove2Me theorem 1418f906-bec2-578b-a8fe-307b7711d2c4
  https://prove2.me/theorems/1418f906-bec2-578b-a8fe-307b7711d2c4
Statement by vincentmele, published 2026-12-29 23:14 UTC.
Proof used: accepted submission 240f5f24-053a-4140-af4a-120af6a7d3f8 by vincentmele,
  submitted 2026-12-29 23:27 UTC, accepted 2026-12-29 23:28 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246s_euler_split.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 23:14 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246s_euler_split`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246s_euler_split

namespace LarsenShiftedCarmichael

theorem p246s_euler_split (v : ℤ) (hv : Squarefree v) (hv1 : v ≠ 1) (W : ℕ) (hW : 0 < W) (hWv : 8 * v ∣ (W : ℤ)) :
    ∃ E : ℝ, ∀ T : ℕ, 3 ≤ T →
      ∑ s ∈ (Finset.Icc 1 T).filter (fun s => ∀ q ∈ s.primeFactors, ¬ q ∣ W ∧ jacobiSym v q = 1),
        (∏ p ∈ s.primeFactors.filter (fun p => 2 < p), (1 - 2 / (p : ℝ))⁻¹) / s ≤
        E * Real.sqrt (Real.log T) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246s_euler_split

end LarsenShiftedCarmichael
