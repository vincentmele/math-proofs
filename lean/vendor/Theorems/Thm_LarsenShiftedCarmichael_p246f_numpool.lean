/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246f_numpool`, Prove2Me theorem 2157fc34-f0f5-563d-afc0-f3db65c64bfa
  https://prove2.me/theorems/2157fc34-f0f5-563d-afc0-f3db65c64bfa
Statement by vincentmele, published 2026-12-30 04:50 UTC.
Proof used: accepted submission 81cab853-7ecb-4b11-95b7-56d545d92605 by vincentmele,
  submitted 2026-12-30 05:04 UTC, accepted 2026-12-30 05:06 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246f_numpool.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 04:50 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246f_numpool`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246f_numpool

namespace LarsenShiftedCarmichael

theorem p246f_numpool (ι : ℝ) (hι : 0 < ι) (hι' : ι ≤ 1 / 1000) (ℓ₀ H n : ℕ) (hℓ₀ : 0 < ℓ₀) (hn : n = 400) :
    ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ (w : ℕ) (t x : ℝ), w = ⌊y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι))⌋₊ → t = y ^ w → x = t ^ (1 / (1 / 5 - 5 * ι)) →
      ∀ (lam L k Cc Ac J' : ℕ), y ^ (1 / 6 - 2 * ι) / (7 * Real.log y ^ 20) ≤ Real.log lam →
      Real.log lam ≤ Real.log 2 + 30 * y ^ (1 / 6 - 2 * ι) * Real.log y →
      (Real.log ((L : ℕ) : ℝ) ≤ y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι))) → 1 ≤ L → 0 < k → (k : ℝ) ≤ x →
      ((y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι)) / Real.log y ^ 21) / w) ^ w ≤ (Cc : ℝ) * (Real.log x * Real.log (Real.log x)) →
      Real.log (Cc : ℝ) ≤ y → Ac ≤ H * lam ^ 10 → Ac ≤ Cc →
      lam ^ 20 ≤ J' → (J' : ℝ) ≤ ((Cc - Ac : ℕ) : ℝ) ^ ι →
      1 ≤ Real.log x ∧ 1 ≤ Real.log x * Real.log (Real.log x) ^ 3 ∧ n ≤ Cc ∧ (n : ℝ) / Real.log x + (Real.sqrt (Real.log (Real.log x)))⁻¹ ≤ 1 ∧
      2 ≤ lam ∧ ((lam * H * ℓ₀ : ℕ) : ℝ) * (2 + Real.log ((L * k * ℓ₀ : ℕ) : ℝ)) ≤ (lam : ℝ) ^ 2 ∧
      4 * (n : ℝ) * ((lam * H * ℓ₀ : ℕ) : ℝ) * (Real.log x * Real.log (Real.log x) ^ 3) ≤ (lam : ℝ) ^ 2 ∧
      16 * lam ^ 9 ≤ lam ^ 10 ∧
      Real.cos (1 / (2 * (lam : ℝ) ^ 2)) ^ (16 * lam ^ 9) ≤ Real.exp (-(lam : ℝ) ^ 5) ∧
      ((L * k * ℓ₀ : ℕ) : ℝ) * ((lam ^ 10).choose (16 * lam ^ 9) : ℝ) *
        (1 - 1 / Real.log x) ^ (lam ^ 10 - 16 * lam ^ 9) ≤ 1 / 4 ∧
      lam ^ 10 ≤ J' ∧ (1 / 2 + ι) * (J' : ℝ) ≤ ((Cc - Ac : ℕ) : ℝ) / 2 ∧
      Real.exp (-(lam : ℝ) ^ 5) + Real.cos (1 / (2 * (lam : ℝ) ^ 2)) ^ J' + 2 * Real.exp (-2 * ι ^ 2 * J') ≤
        ((L * k * ℓ₀ : ℕ) : ℝ)⁻¹ * (J' : ℝ)⁻¹ ^ (lam ^ 2 + 1) / 2 ∧
      (Ac : ℝ) * ((lam ^ 10 : ℕ) : ℝ) / Cc ≤ 1 / 4 := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246f_numpool

end LarsenShiftedCarmichael
