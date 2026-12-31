/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246i_gsmallmu`, Prove2Me theorem 48cf4693-fe0a-5bed-a6c4-884252d5b91b
  https://prove2.me/theorems/48cf4693-fe0a-5bed-a6c4-884252d5b91b
Statement by vincentmele, published 2026-12-30 09:18 UTC.
Proof used: accepted submission 05a3b953-33be-47ae-b4ec-7cf30210dfb4 by vincentmele,
  submitted 2026-12-30 10:51 UTC, accepted 2026-12-30 10:58 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246i_gsmallmu.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 09:18 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246i_gsmallmu`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246i_gsmallmu

namespace LarsenShiftedCarmichael

open NumberField.InfinitePlace in
theorem p246i_gsmallmu (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : Module.finrank ℚ K = n)
    (hn2 : 2 ≤ n) (t : ℝ)
    (ht : |t| ≤ 4 * ((n : ℝ) + 1) ^ 2) :
    ‖((Complex.Gammaℝ (1 - (((-1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ nrRealPlaces K *
            Complex.Gammaℂ (1 - (((-1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ nrComplexPlaces K) /
          ((Complex.Gammaℝ (((-1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ nrRealPlaces K *
              Complex.Gammaℂ (((-1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ nrComplexPlaces K) *
            ∏ j ∈ Finset.range (n + 1), ((((-1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) + (j : ℂ))))‖ ≤ ((n : ℝ) + 1) ^ (6 * ((n : ℝ) + 1)) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246i_gsmallmu

end LarsenShiftedCarmichael
