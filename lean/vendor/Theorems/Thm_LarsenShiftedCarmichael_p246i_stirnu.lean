/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246i_stirnu`, Prove2Me theorem 3247840d-b974-5c33-ab94-f5f7d2a326a5
  https://prove2.me/theorems/3247840d-b974-5c33-ab94-f5f7d2a326a5
Statement by vincentmele, published 2026-12-30 09:19 UTC.
Proof used: accepted submission b9e826c2-a83a-48d7-91c1-c968ea822348 by vincentmele,
  submitted 2026-12-30 10:48 UTC, accepted 2026-12-30 10:51 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246i_stirnu.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 09:19 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246i_stirnu`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246i_stirnu

namespace LarsenShiftedCarmichael

open NumberField.InfinitePlace in
theorem p246i_stirnu (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : Module.finrank ℚ K = n)
    (hn2 : 2 ≤ n) (f : ℝ → ℂ)
    (hf : ∀ t : ℝ, f t =
        ((Complex.Gammaℝ (1 - (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ nrRealPlaces K *
            Complex.Gammaℂ (1 - (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ nrComplexPlaces K) /
          ((Complex.Gammaℝ (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ nrRealPlaces K *
              Complex.Gammaℂ (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ nrComplexPlaces K) * (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I)))) :
    ContinuousOn (deriv f) (Set.Ici (4 * ((n : ℝ) + 1) ^ 2)) ∧
    ∀ t : ℝ, 4 * ((n : ℝ) + 1) ^ 2 ≤ t →
      HasDerivAt f (deriv f t) t ∧
      ‖f t‖ ≤ ((n : ℝ) + 1) ^ (4 * ((n : ℝ) + 1)) * t ^ (-(1 / 2 : ℝ)) ∧
      ‖deriv f t + Complex.I * (n : ℂ) * ((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ) * f t‖ ≤
        ((n : ℝ) + 1) ^ (6 * ((n : ℝ) + 1)) * t ^ (-(3 / 2 : ℝ)) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246i_stirnu

end LarsenShiftedCarmichael
