/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.p244j_lower_induction`, Prove2Me theorem 9ab0370a-14a5-53d9-84a9-f1d9c0e77169
  https://prove2.me/theorems/9ab0370a-14a5-53d9-84a9-f1d9c0e77169
Statement by vincentmele, published 2026-12-27 13:28 UTC.
Proof used: accepted submission 2656702d-3dcb-4d32-bd9b-23b0d3c8d36e by vincentmele,
  submitted 2026-12-27 13:33 UTC, accepted 2026-12-27 13:36 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_p244j_lower_induction.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 13:28 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_p244j_lower_induction`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_p244j_lower_induction

namespace GP2aLowerHalf

theorem p244j_lower_induction (θ₀ δ' : ℝ) (hθ0 : 0 < θ₀) (hθ1 : θ₀ < 1) (hδ0 : 0 < δ') (hδ1 : δ' ≤ 1) :
    ∃ B y₀ : ℝ, 0 < B ∧ ∀ y t : ℝ, y₀ ≤ y → 1 ≤ t →
      3 * (Real.log t / Real.log 2) + 3 ≤ (Nat.primeCounting ⌊y ^ θ₀⌋₊ : ℝ) →
      t * Real.exp (-2) / 2 * Real.exp (-((1 + δ') * (Real.log t / Real.log y) *
        Real.log (Real.log t / Real.log y) + B * (Real.log t / Real.log y))) ≤ (PsiStar t y : ℝ) := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_p244j_lower_induction

end GP2aLowerHalf
