/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246i_koscnu`, Prove2Me theorem a9b11739-fbf3-55a5-8162-999a72e5867d
  https://prove2.me/theorems/a9b11739-fbf3-55a5-8162-999a72e5867d
Statement by vincentmele, published 2026-12-30 08:07 UTC.
Proof used: accepted submission 1a851c87-21bf-4516-ae2a-d365ff246c49 by vincentmele,
  submitted 2026-12-30 09:27 UTC, accepted 2026-12-30 11:02 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246i_koscnu.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 08:07 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246i_koscnu`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246i_koscnu

namespace LarsenShiftedCarmichael

open NumberField.InfinitePlace in
theorem p246i_koscnu (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : Module.finrank ℚ K = n)
    (hn2 : 2 ≤ n) (lam T : ℝ) :
    ‖∫ t in (-T)..T, Complex.exp ((lam : ℂ) * (t : ℂ) * Complex.I) *
        ((Complex.Gammaℝ (1 - (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ nrRealPlaces K *
            Complex.Gammaℂ (1 - (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ nrComplexPlaces K) /
          ((Complex.Gammaℝ (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ nrRealPlaces K *
              Complex.Gammaℂ (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ nrComplexPlaces K) * (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I)))‖ ≤
      ((n : ℝ) + 1) ^ (12 * ((n : ℝ) + 1)) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246i_koscnu

end LarsenShiftedCarmichael
