/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246t_kphase`, Prove2Me theorem 6974597f-4894-5dda-84e7-e783ddcfe742
  https://prove2.me/theorems/6974597f-4894-5dda-84e7-e783ddcfe742
Statement by vincentmele, published 2026-12-30 10:21 UTC.
Proof used: accepted submission c97c4b0c-48a4-49a0-9781-364ee742c7c3 by vincentmele,
  submitted 2026-12-30 10:32 UTC, accepted 2026-12-30 10:34 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246t_kphase.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 10:21 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246t_kphase`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246t_kphase

namespace LarsenShiftedCarmichael

theorem p246t_kphase (n r1 r2 m : ℕ) (hn : r1 + 2 * r2 = n) (σ t : ℝ)
    (hx0 : 0 < σ + (m : ℝ)) (hx1 : σ + (m : ℝ) ≤ 3 / 2)
    (hcos : 1 / 16 ≤ Real.cos (Real.pi * σ / 2) ^ 2) (hsin : 1 / 4 ≤ Real.sin (Real.pi * σ) ^ 2)
    (ht : 1 ≤ t) :
    ‖(n : ℂ) * ((Real.log (2 * Real.pi) : ℝ) : ℂ)
        - (n : ℂ) * Complex.digamma ((σ : ℂ) + (t : ℂ) * Complex.I + (m : ℂ))
        + (r1 : ℂ) * ((Real.pi : ℂ) / 2) *
            (Complex.sin ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I) / 2) /
              Complex.cos ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I) / 2))
        - (r2 : ℂ) * (Real.pi : ℂ) *
            (Complex.cos ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)) /
              Complex.sin ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)))
        + (n : ℂ) * ((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ)‖ ≤ 12 * (n : ℝ) / t := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246t_kphase

end LarsenShiftedCarmichael
