/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246f_sizes_y`, Prove2Me theorem d650bb76-ff03-569e-8fea-8df0982fa654
  https://prove2.me/theorems/d650bb76-ff03-569e-8fea-8df0982fa654
Statement by vincentmele, published 2026-12-30 05:02 UTC.
Proof used: accepted submission ef4d3fbf-fde6-4f76-bd28-c228cad1da64 by vincentmele,
  submitted 2026-12-30 05:23 UTC, accepted 2026-12-30 05:25 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246f_sizes_y.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 05:02 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246f_sizes_y`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246f_sizes_y

namespace LarsenShiftedCarmichael

theorem p246f_sizes_y (ι : ℝ) (hι : 0 < ι) (hι' : ι ≤ 1 / 1000) (ℓ₀ n B₀ : ℕ) (c X₀ : ℝ)
    (hc : 0 < c) :
    ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ (w : ℕ) (t x : ℝ),
      w = ⌊y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι))⌋₊ → t = y ^ w → x = t ^ (1 / (1 / 5 - 5 * ι)) →
      16 ≤ y ∧ y ≤ x ∧ 8 ≤ x ∧ X₀ ≤ x ∧ (B₀ : ℝ) < x ∧ (ℓ₀ : ℝ) < y ^ ((1 : ℝ) / 6 - ι) ∧
      Real.sqrt y ≤ y / (2 ^ 6 * Real.log y ^ 10) ∧
      x + 1 < Real.sqrt y ^ w * (x / Real.log x ^ 3) ∧
      (((⌊y⌋₊ ^ w * ⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ x ^ (2 : ℝ)) ∧
      (∀ K₁c K₂c : ℝ, c * x / (Real.log x * Real.log (Real.log x)) ≤ K₁c →
        c * x / (Real.log x * Real.log (Real.log x)) ≤ K₂c →
        K₁c * (2 * x / Real.log x ^ 2 + (1 + 2 ^ ((2 * n + 1 : ℝ) / ι)) * ℓ₀ * x /
            (Real.log x * Real.log (Real.log x) ^ 2)) +
          K₂c * (2 * x / Real.log x ^ 2 + (1 + 2 ^ ((2 * n + 1 : ℝ) / ι)) * ℓ₀ * x /
            (Real.log x * Real.log (Real.log x) ^ 2)) < K₁c * K₂c) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246f_sizes_y

end LarsenShiftedCarmichael
