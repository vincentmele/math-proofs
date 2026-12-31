/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246p_locprod`, Prove2Me theorem a77d9fc7-6501-50e3-992e-95d5dd195d26
  https://prove2.me/theorems/a77d9fc7-6501-50e3-992e-95d5dd195d26
Statement by vincentmele, published 2026-12-29 18:23 UTC.
Proof used: accepted submission 528c48b8-9ecd-4544-8ea0-3d13523e6618 by vincentmele,
  submitted 2026-12-29 18:26 UTC, accepted 2026-12-29 18:28 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246p_locprod.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 18:23 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246p_locprod`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246p_locprod

namespace LarsenShiftedCarmichael

theorem p246p_locprod :
    ∃ K : ℝ, 2 ≤ K ∧ ∀ (s : Finset ℕ), (∀ p ∈ s, p.Prime) → ∀ z₁ z₂ : ℝ, 2 ≤ z₁ → z₁ ≤ z₂ →
      ∏ p ∈ s.filter (fun p : ℕ => z₁ ≤ (p : ℝ) ∧ (p : ℝ) < z₂),
          (1 - (if p = 2 then (1 / 2 : ℝ) else 1 / ((p : ℝ) - 1)))⁻¹ ≤
        Real.log z₂ / Real.log z₁ * (1 + K / Real.log z₁) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246p_locprod

end LarsenShiftedCarmichael
