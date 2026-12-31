/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246n_window`, Prove2Me theorem 37afc006-5db6-59c3-b556-6d844f13cf2d
  https://prove2.me/theorems/37afc006-5db6-59c3-b556-6d844f13cf2d
Statement by vincentmele, published 2026-12-30 04:21 UTC.
Proof used: accepted submission 6d4557d2-3010-4147-b96a-56eb01fb0112 by vincentmele,
  submitted 2026-12-30 04:40 UTC, accepted 2026-12-30 04:44 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246n_window.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 04:21 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246n_window`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246n_window

namespace LarsenShiftedCarmichael

theorem p246n_window (ι c C A c₀ ε : ℝ) (hι : 0 < ι) (hc : 0 < c) (hC : 1 < C) (hA : 0 < A)
    (hc₀ : 0 < c₀) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      1 < x ∧ 4 / ε ≤ Real.log x ∧ 2 ≤ Real.log x ∧ 1 ≤ Real.log (Real.log x) ∧
      Real.log x / Real.log (Real.log x) ^ 3 < x ^ ι ∧
      4 * (⌊1 / ι⌋₊ : ℝ) * Real.log x ^ (⌊1 / ι⌋₊ + 6) ≤ x ^ ι ∧
      ∀ s : ℕ, 3 ≤ s → (s : ℝ) < Real.log x / Real.log (Real.log x) ^ 3 →
      ∀ X : ℝ, x ^ ι ≤ 2 * X → X ≤ x → ∀ n : ℕ,
        3 * C * (s + 1) * Real.log x ≤ n * Real.log (2 * X) →
        n * Real.log (2 * X) ≤ 3 * C * (s + 1) * Real.log x + Real.log (2 * X) →
        4 * (n : ℝ) ≤ Real.log x ∧ 16 ≤ (2 * X) ^ n ∧
        (4 * Real.log x ^ 5) ^ n * (n : ℝ) ^ (n * ⌊1 / ι⌋₊) *
          (4 * (1 + Real.log ((2 * X) ^ n)) ^ (s - 1) / x ^ c +
            4 * Real.exp (A * (s + 1) * Real.log (s + Real.log ((2 * X) ^ n) + 2 * C * Real.log x)) *
              (Real.exp (-c₀ * Real.sqrt (Real.log ((2 * X) ^ n))) +
                x ^ (2 * C) * ((2 * X) ^ n) ^ (-1 / ((s : ℝ) + 1)) +
                ((2 * X) ^ n) ^ (-1 / (2 * ((s : ℝ) + 1))))) < 1 := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246n_window

end LarsenShiftedCarmichael
