/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246i_shift`, Prove2Me theorem 0d59f7a4-cde5-5fee-b868-f4e379cb4022
  https://prove2.me/theorems/0d59f7a4-cde5-5fee-b868-f4e379cb4022
Statement by vincentmele, published 2026-12-30 07:14 UTC.
Proof used: accepted submission db3e1bb2-0098-44a1-afe8-f691ec7a1387 by vincentmele,
  submitted 2026-12-30 07:14 UTC, accepted 2026-12-30 07:17 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246i_shift.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 07:14 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246i_shift`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246i_shift

namespace LarsenShiftedCarmichael

theorem p246i_shift (n : ℕ) (R : ℂ → ℂ) (hR : Differentiable ℂ R) (c : ℝ) (hc0 : -1 < c)
    (hc1 : c < 0) (C A : ℝ) (hA : A < (n : ℝ) + 1)
    (hgr : ∀ s : ℂ, c ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| → ‖R s‖ ≤ C * |s.im| ^ A) (y : ℝ) (hy : 0 < y) :
    ∫ t : ℝ, (y : ℂ) ^ ((2 : ℂ) + (n : ℂ) + (t : ℂ) * Complex.I) * R (2 + (t : ℂ) * Complex.I) /
        ((2 + (t : ℂ) * Complex.I - 1) *
          ∏ j ∈ Finset.range (n + 1), (2 + (t : ℂ) * Complex.I + (j : ℂ))) =
      2 * (Real.pi : ℂ) * (R 1 * (y : ℂ) ^ (n + 1) / ((n + 1).factorial : ℂ) -
          R 0 * (y : ℂ) ^ n / (n.factorial : ℂ)) +
        ∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + (n : ℂ) + (t : ℂ) * Complex.I) * R ((c : ℂ) + (t : ℂ) * Complex.I) /
          (((c : ℂ) + (t : ℂ) * Complex.I - 1) *
            ∏ j ∈ Finset.range (n + 1), ((c : ℂ) + (t : ℂ) * Complex.I + (j : ℂ))) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246i_shift

end LarsenShiftedCarmichael
