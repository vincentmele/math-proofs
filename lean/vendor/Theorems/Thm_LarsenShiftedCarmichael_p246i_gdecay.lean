/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246i_gdecay`, Prove2Me theorem 924690fa-8fc0-5590-9fde-bbf87dee55f0
  https://prove2.me/theorems/924690fa-8fc0-5590-9fde-bbf87dee55f0
Statement by vincentmele, published 2026-12-30 08:16 UTC.
Proof used: accepted submission 9abd067b-1f9e-4a5f-930d-128a4f7b2e65 by vincentmele,
  submitted 2026-12-30 08:26 UTC, accepted 2026-12-30 08:28 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246i_gdecay.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 08:16 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246i_gdecay`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246i_gdecay

namespace LarsenShiftedCarmichael

open NumberField.InfinitePlace in
theorem p246i_gdecay (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : Module.finrank ℚ K = n)
    (hn2 : 2 ≤ n) :
    ∃ C : ℝ, ∀ s : ℂ, (-1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) ≤ s.re → s.re ≤ -1 / 4 → 1 ≤ |s.im| →
      ‖(Complex.Gammaℝ (1 - s) ^ nrRealPlaces K * Complex.Gammaℂ (1 - s) ^ nrComplexPlaces K) /
          ((Complex.Gammaℝ s ^ nrRealPlaces K * Complex.Gammaℂ s ^ nrComplexPlaces K) *
            ∏ j ∈ Finset.range (n + 1), (s + (j : ℂ)))‖ ≤ C * |s.im| ^ (-(1 / 2 : ℝ)) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246i_gdecay

end LarsenShiftedCarmichael
