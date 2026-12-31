/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246u_scale`, Prove2Me theorem d264856e-2f84-5a74-90d2-5780e625c930
  https://prove2.me/theorems/d264856e-2f84-5a74-90d2-5780e625c930
Statement by vincentmele, published 2026-12-30 02:14 UTC.
Proof used: accepted submission d2417e7e-5989-4f92-b80e-dd3d0dd5d331 by vincentmele,
  submitted 2026-12-30 02:35 UTC, accepted 2026-12-30 02:37 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246u_scale.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 02:14 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246u_scale`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246u_scale

namespace LarsenShiftedCarmichael

theorem p246u_scale (ι δ ρ : ℝ) (hι : 0 < ι) (hι' : ι ≤ 1 / 100) (hδ : 4 * ι < δ) (hδ' : δ ≤ 1 / 5 - ι)
    (hρ : 0 < ρ) (hρ' : ρ < 1 / 6 - 2 * ι) (X₀ η C c : ℝ) (hη : 0 < η) (hc : 0 < c) (γ : ℝ)
    (hγ : 1 / 6 - 2 * ι + ι * ρ < γ) :
    ∃ y₁ : ℝ, 1 ≤ y₁ ∧ ∀ y : ℝ, y₁ ≤ y → ∀ (w : ℕ) (t x : ℝ),
      w = ⌊y ^ (1 / 6 - 2 * ι + ι * ρ)⌋₊ → t = y ^ w → x = t ^ (1 / (δ - 4 * ι)) →
      1 ≤ w ∧ (w : ℝ) ≤ y ^ ((1 : ℝ) / 4) ∧ X₀ ≤ x ∧ 1 < x ∧ Real.exp 1 ≤ Real.log x ∧
      Real.log x ≤ y ^ γ ∧ y ≤ x ^ (ι / 2) ∧ t = x ^ (δ - 4 * ι) ∧ Real.log x ≤ 2 ^ w ∧
      2 * Real.log (Real.log x) ≤ c * Real.log x ^ 2 ∧
      C * y ^ (1 / 6 - 2 * ι) * (2 / y ^ ((1 / 6 - 2 * ι) * (1 + ι))) ≤ η ∧
      2 ≤ y ^ ((1 / 6 - 2 * ι) * (1 + ι)) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246u_scale

end LarsenShiftedCarmichael
