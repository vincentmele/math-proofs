/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246l_l6region`, Prove2Me theorem af265366-ae2d-5b43-b736-922a0f9f3e2f
  https://prove2.me/theorems/af265366-ae2d-5b43-b736-922a0f9f3e2f
Statement by vincentmele, published 2026-12-29 16:47 UTC.
Proof used: accepted submission 25ae7c6d-5023-49d8-b972-f583ce1899ca by vincentmele,
  submitted 2026-12-29 16:48 UTC, accepted 2026-12-29 16:49 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246l_l6region.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 16:47 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246l_l6region`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246l_l6region

namespace LarsenShiftedCarmichael

theorem p246l_l6region :
    ∃ c' c₁ c₂ C : ℝ, 0 < c' ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < C ∧
      (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (β : ℝ),
        1 - c' / Real.log ((q : ℝ) * 2) ≤ β → β < 1 →
          DirichletCharacter.LFunction χ (β : ℂ) = 0 → χ ≠ 1 ∧ χ.IsQuadratic) ∧
      (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (N : ℕ), 2 ≤ N →
        (q : ℝ) ≤ Real.exp (c₂ * Real.sqrt (Real.log N)) → ∀ T : ℝ,
        (∀ β : ℝ, 1 - c' / Real.log ((q : ℝ) * 2) ≤ β → β < 1 →
          DirichletCharacter.LFunction χ (β : ℂ) = 0 → β ≤ T) →
          ‖(∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q)) -
              (if χ = 1 then (N : ℂ) else 0)‖
            ≤ C * N * Real.exp (-c₁ * Real.sqrt (Real.log N)) + 4 * (N : ℝ) ^ T) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246l_l6region

end LarsenShiftedCarmichael
