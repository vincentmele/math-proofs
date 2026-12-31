/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246u_levels`, Prove2Me theorem 13b7a1e8-2cd6-5e22-8734-67f2fb1ce3c2
  https://prove2.me/theorems/13b7a1e8-2cd6-5e22-8734-67f2fb1ce3c2
Statement by vincentmele, published 2026-12-30 02:14 UTC.
Proof used: accepted submission 7a6bb1d6-6a16-4d47-b468-dcf79534a7a1 by vincentmele,
  submitted 2026-12-30 02:29 UTC, accepted 2026-12-30 02:33 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246u_levels.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 02:14 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246u_levels`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246u_levels

namespace LarsenShiftedCarmichael

theorem p246u_levels (ι δ : ℝ) (hι : 0 < ι) (hι' : ι ≤ 1 / 100) (hδ : 4 * ι < δ) (hδ' : δ ≤ 1 / 5) (M X₀ : ℝ) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ x : ℝ, 1 < x → L₀ ≤ Real.log x → ∀ d p : ℕ, 1 ≤ d → (d : ℝ) ≤ x ^ (δ - 4 * ι) →
      x ^ ι < (p : ℝ) → (p : ℝ) ≤ x ^ (5 * ι / 4) →
      ((2 * p * d : ℕ) : ℝ) ≤ (x / (2 * p)) ^ (δ - 2 * ι - 7 * ι ^ 2) ∧
      (x / (2 * p)) ^ ((δ - 2 * ι - 7 * ι ^ 2) + 2 * (1 + ι) * (ι * (1 + 2 * ι))) ≤ x ^ δ ∧
      x ^ ι < (x / (2 * p)) ^ (ι * (1 + 2 * ι)) ∧ M ≤ Real.log (x / (2 * p)) ∧ X₀ ≤ x / (2 * p) ∧
      Real.log (x / (2 * p)) ≤ Real.log x ∧ 0 < Real.log (x / (2 * p)) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246u_levels

end LarsenShiftedCarmichael
