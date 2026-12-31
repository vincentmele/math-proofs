/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246i_nudecay`, Prove2Me theorem e450a76e-a718-55a3-bf53-99615de32f53
  https://prove2.me/theorems/e450a76e-a718-55a3-bf53-99615de32f53
Statement by vincentmele, published 2026-12-30 08:48 UTC.
Proof used: accepted submission bd0b8536-6726-44c4-801b-c4a6927f6505 by vincentmele,
  submitted 2026-12-30 08:58 UTC, accepted 2026-12-30 09:00 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246i_nudecay.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 08:48 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246i_nudecay`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246i_nudecay

namespace LarsenShiftedCarmichael

open NumberField.InfinitePlace in
theorem p246i_nudecay (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : Module.finrank ℚ K = n)
    (hn2 : 2 ≤ n) :
    ∃ C : ℝ, ∀ s : ℂ, (-1 / 4 : ℝ) ≤ s.re → s.re ≤ 1 / 2 - 1 / (2 * (n : ℝ)) → 1 ≤ |s.im| →
      ‖(Complex.Gammaℝ (1 - s) ^ nrRealPlaces K * Complex.Gammaℂ (1 - s) ^ nrComplexPlaces K) /
          ((Complex.Gammaℝ s ^ nrRealPlaces K * Complex.Gammaℂ s ^ nrComplexPlaces K) *
            ∏ j ∈ Finset.range (n + 1), (s + (j : ℂ)))‖ ≤ C * |s.im| ^ (-(3 / 2 : ℝ)) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246i_nudecay

end LarsenShiftedCarmichael
