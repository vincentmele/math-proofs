/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246i_kmu`, Prove2Me theorem 625b98f4-a06e-579d-9982-107d2185baa4
  https://prove2.me/theorems/625b98f4-a06e-579d-9982-107d2185baa4
Statement by vincentmele, published 2026-12-30 08:07 UTC.
Proof used: accepted submission 5c67a300-958c-4d6d-91ba-41d121dc16b5 by vincentmele,
  submitted 2026-12-30 08:16 UTC, accepted 2026-12-30 08:28 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246i_kmu.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 08:07 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246i_kmu`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246i_kmu

namespace LarsenShiftedCarmichael

open NumberField NumberField.InfinitePlace in
theorem p246i_kmu (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : Module.finrank ℚ K = n)
    (hn2 : 2 ≤ n) (A : ℝ)
    (hA : ∀ lam T : ℝ, ‖∫ t in (-T)..T, Complex.exp ((lam : ℂ) * (t : ℂ) * Complex.I) *
        ((Complex.Gammaℝ (1 - (((-1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ nrRealPlaces K *
            Complex.Gammaℂ (1 - (((-1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ nrComplexPlaces K) /
          ((Complex.Gammaℝ (((-1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ nrRealPlaces K *
              Complex.Gammaℂ (((-1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ nrComplexPlaces K) *
            ∏ j ∈ Finset.range (n + 1), ((((-1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) + (j : ℂ))))‖ ≤ A)
    (Kc : ℝ → ℂ)
    (hKc : ∀ w : ℝ, Kc w = ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ,
      (w : ℂ) ^ ((((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) + (n : ℂ)) *
        ((|(discr K : ℝ)| : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
        ((Complex.Gammaℝ (1 - (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ nrRealPlaces K *
            Complex.Gammaℂ (1 - (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ nrComplexPlaces K) /
          ((Complex.Gammaℝ (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ nrRealPlaces K *
              Complex.Gammaℂ (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ nrComplexPlaces K) *
            ∏ j ∈ Finset.range (n + 1), ((((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) + (j : ℂ))))) :
    ∀ w : ℝ, 0 < w → ‖Kc w‖ ≤ A / (2 * Real.pi) * |(discr K : ℝ)| ^ (1 + 1 / (2 * (n : ℝ))) *
      w ^ ((n : ℝ) - 1 / 2 - 1 / (2 * (n : ℝ))) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246i_kmu

end LarsenShiftedCarmichael
