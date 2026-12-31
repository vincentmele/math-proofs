/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246i_gint`, Prove2Me theorem 07e77c91-5dc5-57b6-9779-cd768f4a875a
  https://prove2.me/theorems/07e77c91-5dc5-57b6-9779-cd768f4a875a
Statement by vincentmele, published 2026-12-30 07:35 UTC.
Proof used: accepted submission a0bef891-c533-4814-8b22-a6abc05400ba by vincentmele,
  submitted 2026-12-30 07:44 UTC, accepted 2026-12-30 07:47 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246i_gint.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 07:35 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246i_gint`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246i_gint

namespace LarsenShiftedCarmichael

open NumberField.InfinitePlace in
theorem p246i_gint (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : Module.finrank ℚ K = n) :
    MeasureTheory.Integrable (fun t : ℝ =>
      (Complex.Gammaℝ (1 - (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ nrRealPlaces K *
          Complex.Gammaℂ (1 - (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ nrComplexPlaces K) /
        ((Complex.Gammaℝ (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ nrRealPlaces K *
            Complex.Gammaℂ (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ nrComplexPlaces K) *
          ∏ j ∈ Finset.range (n + 1), (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I + (j : ℂ)))) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246i_gint

end LarsenShiftedCarmichael
