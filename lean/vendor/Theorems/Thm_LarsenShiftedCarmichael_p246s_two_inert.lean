/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246s_two_inert`, Prove2Me theorem 13762bf0-e624-5c2f-be17-63e255cbb906
  https://prove2.me/theorems/13762bf0-e624-5c2f-be17-63e255cbb906
Statement by vincentmele, published 2026-12-29 23:14 UTC.
Proof used: accepted submission e86b1fd9-5ea9-4df4-92fc-22daba2b7543 by vincentmele,
  submitted 2026-12-29 23:28 UTC, accepted 2026-12-29 23:30 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246s_two_inert.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 23:14 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246s_two_inert`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246s_two_inert

namespace LarsenShiftedCarmichael

theorem p246s_two_inert (v : ℤ) (hv : Squarefree v) (hv1 : v ≠ 1) (W : ℕ) (hW : 0 < W) (hWv : 8 * v ∣ (W : ℤ)) :
    ∃ C₂ : ℝ, ∀ η : ℝ, 0 < η → η ≤ 1 / 6 → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      ({p : ℕ | p.Prime ∧ (p : ℝ) ≤ x ∧ ∃ s ℓ₁ ℓ₂ : ℕ, (∀ q ∈ s.primeFactors, ¬ q ∣ W ∧ jacobiSym v q = 1) ∧
          ℓ₁.Prime ∧ ℓ₂.Prime ∧ x ^ (1 / 2 - η) ≤ (ℓ₁ : ℝ) ∧ ℓ₁ < ℓ₂ ∧ (p - 1) / 2 = s * ℓ₁ * ℓ₂}.ncard : ℝ) ≤
        C₂ * η ^ ((3 : ℝ) / 2) * x / Real.log x ^ ((3 : ℝ) / 2) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246s_two_inert

end LarsenShiftedCarmichael
