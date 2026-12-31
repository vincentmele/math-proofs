/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `Complex.gamma_ratio_fixed_shift_vertical_bound`, Prove2Me theorem 20e39f57-31ae-4b78-a16b-0300ee00fb9a
  https://prove2.me/theorems/20e39f57-31ae-4b78-a16b-0300ee00fb9a
Statement by GeorgeCoote, published 2026-11-21 20:10 UTC.
Proof used: accepted submission 9ae41b39-b126-4e24-809a-4c480fbd1147 by sflicht,
  submitted 2026-11-21 20:17 UTC, accepted 2026-11-21 20:18 UTC;
  its module is `vendor/Proofs/Sol_Complex_gamma_ratio_fixed_shift_vertical_bound.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-11-21 20:10 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_Complex_gamma_ratio_fixed_shift_vertical_bound`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import P2MRelease.Close
import Proofs.Sol_Complex_gamma_ratio_fixed_shift_vertical_bound

set_option autoImplicit false

theorem Complex.gamma_ratio_fixed_shift_vertical_bound
    (a b u v k : ℝ) (hk : 0 < k) :
    ∃ C T : ℝ, 0 ≤ C ∧ 1 ≤ T ∧
      ∀ (t : ℝ) (z w : ℂ), T ≤ |t| →
        z.re = a → w.re = b → z.im = u - k * t → w.im = v + k * t →
        ‖Complex.Gamma z / Complex.Gamma w‖ ≤ C * |t| ^ (a - b) := by p2m_close @P2MRelease.sol_Complex_gamma_ratio_fixed_shift_vertical_bound
