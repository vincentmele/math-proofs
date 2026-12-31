/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246f_numscale`, Prove2Me theorem c02efbe7-0968-573c-a439-60af8a80fe4b
  https://prove2.me/theorems/c02efbe7-0968-573c-a439-60af8a80fe4b
Statement by vincentmele, published 2026-12-30 04:50 UTC.
Proof used: accepted submission 05191d65-cf1a-4db2-9d33-1f3588c2d2aa by vincentmele,
  submitted 2026-12-30 05:01 UTC, accepted 2026-12-30 05:03 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246f_numscale.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 04:50 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246f_numscale`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246f_numscale

namespace LarsenShiftedCarmichael

theorem p246f_numscale (ι : ℝ) (hι : 0 < ι) (hι' : ι ≤ 1 / 1000) (H : ℕ) :
    ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ (w : ℕ) (t x : ℝ), w = ⌊y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι))⌋₊ → t = y ^ w → x = t ^ (1 / (1 / 5 - 5 * ι)) →
      ∀ (lam L k₁ k₂ C₁ C₂ A₁ A₂ : ℕ), y ^ (1 / 6 - 2 * ι) / (7 * Real.log y ^ 20) ≤ Real.log lam →
      Real.log lam ≤ Real.log 2 + 30 * y ^ (1 / 6 - 2 * ι) * Real.log y →
      (Real.log ((L : ℕ) : ℝ) ≤ y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι))) → 1 ≤ L → 0 < k₁ → (k₁ : ℝ) ≤ x →
      ((y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι)) / Real.log y ^ 21) / w) ^ w ≤ (C₁ : ℝ) * (Real.log x * Real.log (Real.log x)) →
      Real.log (C₁ : ℝ) ≤ y → A₁ ≤ H * lam ^ 10 → A₁ ≤ C₁ →
      (Real.log ((L : ℕ) : ℝ) ≤ y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι))) → 1 ≤ L → 0 < k₂ → (k₂ : ℝ) ≤ x →
      ((y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι)) / Real.log y ^ 21) / w) ^ w ≤ (C₂ : ℝ) * (Real.log x * Real.log (Real.log x)) →
      Real.log (C₂ : ℝ) ≤ y → A₂ ≤ H * lam ^ 10 → A₂ ≤ C₂ →
      y ≤ ((lam ^ 10 : ℕ) : ℝ) ∧ 2 ≤ ⌊y⌋₊ ^ w * ⌊x⌋₊ + 1 ∧
      Real.log ((⌊y⌋₊ ^ w * ⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ 7 * y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι)) * Real.log y ∧
      Real.log ((lam ^ 10 : ℕ) : ℝ) ≤ 400 * y ^ (1 / 6 - 2 * ι) * Real.log y ∧
      y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι)) * Real.log y / 100 ≤ Real.log ((min (C₁ - A₁) (C₂ - A₂) : ℕ) : ℝ) ∧
      Real.log ((min (C₁ - A₁) (C₂ - A₂) : ℕ) : ℝ) ≤ y := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246f_numscale

end LarsenShiftedCarmichael
