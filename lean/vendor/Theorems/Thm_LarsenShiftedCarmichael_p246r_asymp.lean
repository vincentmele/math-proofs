/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246r_asymp`, Prove2Me theorem 5072452a-0e8d-56e0-b80e-d6f9e04e28d2
  https://prove2.me/theorems/5072452a-0e8d-56e0-b80e-d6f9e04e28d2
Statement by vincentmele, published 2026-12-30 00:56 UTC.
Proof used: accepted submission dec82f95-b58b-4b19-876a-8d8f577be7c3 by vincentmele,
  submitted 2026-12-30 01:06 UTC, accepted 2026-12-30 01:10 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246r_asymp.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 00:56 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246r_asymp`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246r_asymp

namespace LarsenShiftedCarmichael

theorem p246r_asymp (ι ρ C : ℝ) (κ : ℕ) (hι : 0 < ι) (hι' : ι ≤ 1 / 100) (hρ : 0 < ρ)
    (hρ' : ρ ≤ 1 / 18 - 3 * ι) (hC : 0 < C) (hκ : 20 ≤ κ) :
    ∀ᶠ y : ℝ in Filter.atTop, 1 ≤ y ∧ 2 ≤ Real.log y ∧ 5120 ≤ Real.log y ∧
      y ^ (ρ - (1 / 6 - 2 * ι)) * Real.log y ^ 3 ≤ 40 * C * Real.log y ^ κ ∧
      64 * (1 + Real.log y) * Real.log y ^ 3 ≤ 40 * C * Real.log y ^ κ ∧
      7 * (⌈2 * Real.log y⌉₊ : ℝ) + (7 * (⌈2 * Real.log y⌉₊ : ℝ)) ^ 6 * (1 + Real.log y) * y ^ ρ *
        Real.log y ^ 3 / (40 * C * Real.log y ^ κ) ≤ Real.exp (-1) * y ^ ρ ∧
      (y + 1) * Real.exp (-(⌈2 * Real.log y⌉₊ : ℝ)) ≤ 1 / 6 ∧
      16 * (y ^ ρ) ^ 2 * Real.log y ^ 6 *
        (y ^ (ρ - (1 / 6 - 2 * ι)) * Real.log y ^ 3 / (40 * C * Real.log y ^ κ)) ≤ C ^ 2 / 2880 ∧
      16 * (y ^ ρ) ^ 2 ≤ C * y / Real.log y ^ 3 ∧
      (y + 1) ^ ⌊y ^ ρ⌋₊ * y ^ ⌊y ^ ρ⌋₊ * (y + 1) *
        Real.exp (-(y ^ (1 / 6 - 2 * ι) / (16 * y ^ ρ * Real.log y ^ (κ + 7)))) ≤ 1 / 6 ∧
      7680 * Real.pi ^ 2 * (Real.logb 4 (16 * Real.pi ^ 2 * y ^ ρ) + 1) ^ 2 ≤ Real.log y ^ 3 ∧
      Real.log y ^ 7 * y ^ ρ ≤ 5 * y ^ 2 ∧
      ∑ p ∈ (Finset.range (⌊y⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ y ^ ((1 : ℝ) / 7) < (p : ℝ)),
        (1 : ℝ) / p ≤ 5 / 2 ∧
      1 + y ^ ((1 : ℝ) / 2) ≤ C * y / Real.log y ^ 3 ∧
      2 * ((y + 1) ^ ⌊y ^ ρ⌋₊ * y ^ ⌊y ^ ρ⌋₊ * (y + 1) + 1) *
        Real.exp (-(y ^ (1 / 6 - 2 * ι) / (3072 * y ^ ρ * Real.log y ^ (κ + 8)))) < 1 ∧
      512 * Real.log y ^ (κ + 8) ≤ y ^ (2 * ι) ∧
      2 * Real.log y ^ κ ≤ y ^ (1 / 6 - 2 * ι + ρ) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246r_asymp

end LarsenShiftedCarmichael
