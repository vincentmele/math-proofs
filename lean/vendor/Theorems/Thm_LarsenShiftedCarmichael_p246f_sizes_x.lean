/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246f_sizes_x`, Prove2Me theorem 61468963-3d8a-5094-a061-30083d392dc5
  https://prove2.me/theorems/61468963-3d8a-5094-a061-30083d392dc5
Statement by vincentmele, published 2026-12-30 05:00 UTC.
Proof used: accepted submission 5feb2c37-6c32-4b4d-bd6b-274ad5a23ebf by vincentmele,
  submitted 2026-12-30 05:21 UTC, accepted 2026-12-30 05:22 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246f_sizes_x.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 05:00 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246f_sizes_x`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246f_sizes_x

namespace LarsenShiftedCarmichael

theorem p246f_sizes_x (ι : ℝ) (hι : 0 < ι) (hι' : ι ≤ 1 / 1000) (B₀ : ℕ) :
    ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ (w : ℕ) (t x : ℝ),
      w = ⌊y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι))⌋₊ → t = y ^ w → x = t ^ (1 / (1 / 5 - 5 * ι)) →
      1 ≤ w ∧ (B₀ : ℝ) < x ^ ι ∧ y < x ^ ι ∧ 1 < x ^ ι ∧
      Real.log x * Real.log (Real.log x) ^ 3 < x ^ ι ∧
      y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι)) / Real.log y ^ 20 * Real.log 2 ≤ y := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246f_sizes_x

end LarsenShiftedCarmichael
