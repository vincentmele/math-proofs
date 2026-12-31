/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246s_inert_omega`, Prove2Me theorem c99d9769-e934-508f-b1bc-817b397d622f
  https://prove2.me/theorems/c99d9769-e934-508f-b1bc-817b397d622f
Statement by vincentmele, published 2026-12-29 23:13 UTC.
Proof used: accepted submission 2a64d7ce-89e8-4382-bd3c-3c2a3f214684 by vincentmele,
  submitted 2026-12-29 23:25 UTC, accepted 2026-12-29 23:26 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246s_inert_omega.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 23:13 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246s_inert_omega`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246s_inert_omega

namespace LarsenShiftedCarmichael

theorem p246s_inert_omega (v : ℤ) (hv : Squarefree v) (hv1 : v ≠ 1) (W : ℕ) (hW : 0 < W) (hWv : 8 * v ∣ (W : ℤ)) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ z₁ z₂ : ℝ, 2 ≤ z₁ → z₁ ≤ z₂ → ∀ F : Finset ℕ,
      (∀ p ∈ F, p.Prime ∧ ¬ p ∣ W ∧ jacobiSym v p = -1 ∧ z₁ ≤ (p : ℝ) ∧ (p : ℝ) < z₂) →
      ∏ p ∈ F, (1 - 1 / ((p : ℝ) - 1))⁻¹ ≤
        Real.sqrt (Real.log z₂ / Real.log z₁) * (1 + K / Real.log z₁) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246s_inert_omega

end LarsenShiftedCarmichael
