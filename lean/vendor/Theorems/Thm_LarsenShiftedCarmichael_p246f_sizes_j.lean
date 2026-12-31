/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246f_sizes_j`, Prove2Me theorem 9f48f606-69bd-5068-b5cb-8c66ae6bfedd
  https://prove2.me/theorems/9f48f606-69bd-5068-b5cb-8c66ae6bfedd
Statement by vincentmele, published 2026-12-30 05:03 UTC.
Proof used: accepted submission 4a76d1e7-ad1f-42de-97f6-94646af02c2e by vincentmele,
  submitted 2026-12-30 05:28 UTC, accepted 2026-12-30 05:32 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246f_sizes_j.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 05:03 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246f_sizes_j`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246f_sizes_j

namespace LarsenShiftedCarmichael

theorem p246f_sizes_j (ι : ℝ) (hι : 0 < ι) (hι' : ι ≤ 1 / 1000) :
    ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ (w : ℕ) (t x : ℝ),
      w = ⌊y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι))⌋₊ → t = y ^ w → x = t ^ (1 / (1 / 5 - 5 * ι)) →
      ∀ (lam Cc : ℕ), y ^ (1 / 6 - 2 * ι) / (7 * Real.log y ^ 20) ≤ Real.log lam →
        Real.log lam ≤ Real.log 2 + 30 * y ^ (1 / 6 - 2 * ι) * Real.log y →
        x ^ ((1 : ℝ) / 200) ≤ (Cc : ℝ) →
        ∃ j : ℕ, 1 ≤ j ∧ 4 * j ≤ (lam ^ 10) ^ 2 ∧ (((⌊y⌋₊ ^ w * ⌊x⌋₊ + 1) ^ (⌈((lam ^ 10 : ℕ) : ℝ) / 2⌉₊ + lam ^ 2) : ℕ) : ℝ) ^ 4 ≤ (x ^ ι / 2) ^ j ∧
          32 * ((j : ℝ) * Real.log x ^ 3 * ((j * ⌊1 / ι⌋₊ + 1 : ℕ) : ℝ) ^ ⌊1 / ι⌋₊) ^ j < (((⌊y⌋₊ ^ w * ⌊x⌋₊ + 1) ^ (⌈((lam ^ 10 : ℕ) : ℝ) / 2⌉₊ + lam ^ 2) : ℕ) : ℝ) ^ 2 ∧
          16 * (2 * (j : ℝ) * Real.log x ^ 3 * ((j * ⌊1 / ι⌋₊ + 1 : ℕ) : ℝ) ^ ⌊1 / ι⌋₊) ^ j <
            ((Cc : ℝ) / (lam ^ 10 : ℕ)) ^ ⌈((lam ^ 10 : ℕ) : ℝ) / 2⌉₊ := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246f_sizes_j

end LarsenShiftedCarmichael
