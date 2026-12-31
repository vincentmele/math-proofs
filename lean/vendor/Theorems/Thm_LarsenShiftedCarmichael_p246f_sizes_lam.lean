/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246f_sizes_lam`, Prove2Me theorem 939ea51e-76cf-5a17-aaaf-6b3936d2b4c9
  https://prove2.me/theorems/939ea51e-76cf-5a17-aaaf-6b3936d2b4c9
Statement by vincentmele, published 2026-12-30 05:03 UTC.
Proof used: accepted submission 6287bea2-3c56-486f-9712-51d8512a302d by vincentmele,
  submitted 2026-12-30 05:25 UTC, accepted 2026-12-30 05:28 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246f_sizes_lam.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 05:03 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246f_sizes_lam`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246f_sizes_lam

namespace LarsenShiftedCarmichael

theorem p246f_sizes_lam (ι : ℝ) (hι : 0 < ι) (hι' : ι ≤ 1 / 1000) (ℓ₀ n Hmax l₀ : ℕ)
    (hℓ₀ : 0 < ℓ₀) (hn : 200 ≤ n) :
    ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ (w : ℕ) (t x : ℝ),
      w = ⌊y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι))⌋₊ → t = y ^ w → x = t ^ (1 / (1 / 5 - 5 * ι)) →
      ∀ (lam L Cc : ℕ), y ^ (1 / 6 - 2 * ι) / (7 * Real.log y ^ 20) ≤ Real.log lam →
        Real.log lam ≤ Real.log 2 + 30 * y ^ (1 / 6 - 2 * ι) * Real.log y →
        Real.log (L : ℝ) ≤ y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι)) → 1 ≤ L →
        ((y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι)) / Real.log y ^ 21) / w) ^ w ≤ (Cc : ℝ) * (Real.log x * Real.log (Real.log x)) →
        2 ≤ lam ∧ ((lam * ℓ₀ : ℕ) : ℝ) * (2 + Real.log ((L * ℓ₀ : ℕ) : ℝ)) ≤ (lam : ℝ) ^ 2 ∧
        ⌈((lam ^ 10 : ℕ) : ℝ) / 2⌉₊ + lam ^ 2 ≤ lam ^ 10 ∧ l₀ ≤ lam ∧
        Real.log (L : ℝ) ≤ (lam : ℝ) / (4 * ℓ₀) ∧ lam ^ 10 ≤ Cc ∧ x ^ ((1 : ℝ) / 200) ≤ (Cc : ℝ) ∧
        Hmax ^ 2 * (lam ^ 10) ^ 4 < Cc ∧ n ≤ Cc ∧ x ≤ (Cc.choose n : ℝ) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246f_sizes_lam

end LarsenShiftedCarmichael
