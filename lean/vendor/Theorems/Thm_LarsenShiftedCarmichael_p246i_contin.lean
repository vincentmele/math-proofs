/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246i_contin`, Prove2Me theorem c5aba2f6-f063-5589-8921-7db96b10742e
  https://prove2.me/theorems/c5aba2f6-f063-5589-8921-7db96b10742e
Statement by vincentmele, published 2026-12-30 06:57 UTC.
Proof used: accepted submission d3e913d9-2e66-43ab-8757-c9bc9564752e by vincentmele,
  submitted 2026-12-30 06:57 UTC, accepted 2026-12-30 06:59 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246i_contin.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 06:57 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246i_contin`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246i_contin

namespace LarsenShiftedCarmichael

theorem p246i_contin (K : Type) [Field K] [NumberField K] :
    ∃ R : ℂ → ℂ, Differentiable ℂ R ∧ R 1 = (NumberField.dedekindZeta_residue K : ℂ) ∧
      (∀ s : ℂ, 1 < s.re → R s = (s - 1) * NumberField.dedekindZeta K s) ∧
      (∀ s : ℂ, s ≠ 0 → s.re < 1 →
        R s / (s - 1) = (((|(NumberField.discr K : ℝ)| : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - s)) *
          (Complex.Gammaℝ (1 - s) ^ NumberField.InfinitePlace.nrRealPlaces K *
              Complex.Gammaℂ (1 - s) ^ NumberField.InfinitePlace.nrComplexPlaces K /
            (Complex.Gammaℝ s ^ NumberField.InfinitePlace.nrRealPlaces K *
              Complex.Gammaℂ s ^ NumberField.InfinitePlace.nrComplexPlaces K)) *
          (R (1 - s) / (-s))) ∧
      ‖R 0‖ ≤ Real.sqrt |(NumberField.discr K : ℝ)| * NumberField.dedekindZeta_residue K ∧ (R 0).im = 0 := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246i_contin

end LarsenShiftedCarmichael
