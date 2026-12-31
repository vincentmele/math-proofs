/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246o_perron`, Prove2Me theorem 87c1e4c1-d63d-5051-b6fb-9d5776fdfe89
  https://prove2.me/theorems/87c1e4c1-d63d-5051-b6fb-9d5776fdfe89
Statement by vincentmele, published 2026-12-30 04:44 UTC.
Proof used: accepted submission 06dfcb6f-d751-461e-94dc-ab51e7768318 by vincentmele,
  submitted 2026-12-30 04:47 UTC, accepted 2026-12-30 04:48 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246o_perron.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 04:44 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246o_perron`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246o_perron

namespace LarsenShiftedCarmichael

theorem p246o_perron (x κ : ℝ) (hx : 0 < x) (hκ : 1 < κ) :
    ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * (x - n) : ℝ) : ℂ) =
      ((x / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, (x : ℂ) ^ ((κ : ℂ) + t * Complex.I) /
          (((κ : ℂ) + t * Complex.I) * ((κ : ℂ) + t * Complex.I + 1) *
            riemannZeta ((κ : ℂ) + t * Complex.I)) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246o_perron

end LarsenShiftedCarmichael
