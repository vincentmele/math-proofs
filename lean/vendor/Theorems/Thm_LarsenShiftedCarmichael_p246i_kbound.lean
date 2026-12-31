/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246i_kbound`, Prove2Me theorem 5334df60-dc61-5e68-bd57-954c7a890917
  https://prove2.me/theorems/5334df60-dc61-5e68-bd57-954c7a890917
Statement by vincentmele, published 2026-12-30 07:35 UTC.
Proof used: accepted submission 5191d1c3-5419-4d80-a135-393376dcdba1 by vincentmele,
  submitted 2026-12-30 08:08 UTC, accepted 2026-12-30 11:02 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246i_kbound.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 07:35 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246i_kbound`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246i_kbound

namespace LarsenShiftedCarmichael

open NumberField NumberField.InfinitePlace in
theorem p246i_kbound (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : Module.finrank ℚ K = n)
    (hn2 : 2 ≤ n) (Kc : ℝ → ℂ)
    (hKc : ∀ w : ℝ, Kc w = ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ,
      (w : ℂ) ^ (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I + (n : ℂ)) *
        ((|(discr K : ℝ)| : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
        ((Complex.Gammaℝ (1 - (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ nrRealPlaces K *
            Complex.Gammaℂ (1 - (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ nrComplexPlaces K) /
          ((Complex.Gammaℝ (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ nrRealPlaces K *
              Complex.Gammaℂ (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ nrComplexPlaces K) *
            ∏ j ∈ Finset.range (n + 1), (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I + (j : ℂ))))) :
    (∀ w : ℝ, 0 < w → |(Kc w).re| ≤ ((n : ℝ) + 1) ^ (16 * ((n : ℝ) + 1)) *
        |(discr K : ℝ)| ^ (1 + 1 / (2 * (n : ℝ))) * w ^ ((n : ℝ) - 1 / 2 - 1 / (2 * (n : ℝ)))) ∧
    (∀ w z : ℝ, 0 < z → z ≤ w →
      |∑ l ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - l) * (n.choose l : ℝ) * (Kc (w + (l : ℝ) * z)).re| ≤
        ((n : ℝ) + 1) ^ (16 * ((n : ℝ) + 1)) * z ^ n * |(discr K : ℝ)| ^ (1 / (2 * (n : ℝ))) *
          w ^ (1 / 2 - 1 / (2 * (n : ℝ)))) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246i_kbound

end LarsenShiftedCarmichael
