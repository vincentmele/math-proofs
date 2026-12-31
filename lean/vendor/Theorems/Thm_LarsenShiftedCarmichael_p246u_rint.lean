/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246u_rint`, Prove2Me theorem 9ffb913f-4151-5e85-bc92-797ae9563545
  https://prove2.me/theorems/9ffb913f-4151-5e85-bc92-797ae9563545
Statement by vincentmele, published 2026-12-30 02:12 UTC.
Proof used: accepted submission f64953b2-479f-4d15-bdd1-d26335c0e527 by vincentmele,
  submitted 2026-12-30 02:23 UTC, accepted 2026-12-30 02:26 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246u_rint.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 02:12 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246u_rint`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246u_rint

namespace LarsenShiftedCarmichael

theorem p246u_rint (η : ℝ) (hη : 0 < η) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ R₁ R₂ : ℝ,
      Real.log x / Real.log (Real.log x) ^ 3 ≤ R₁ → R₂ ≤ Real.log x * Real.log (Real.log x) ^ 3 →
      ∑ r ∈ (Finset.Icc 1 ⌊R₂⌋₊).filter (fun r : ℕ => r.Prime ∧ R₁ ≤ (r : ℝ)), (1 : ℝ) / ((r : ℝ) - 1) ≤ η := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246u_rint

end LarsenShiftedCarmichael
