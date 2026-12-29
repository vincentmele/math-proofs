/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.p244g_ctrl_power`, Prove2Me theorem 8c8a3909-0908-5c46-a4f6-ef57a68b59f0
  https://prove2.me/theorems/8c8a3909-0908-5c46-a4f6-ef57a68b59f0
Statement by vincentmele, published 2026-12-27 13:02 UTC.
Proof used: accepted submission 1f3aaf87-6711-495c-a533-623616945fa3 by vincentmele,
  submitted 2026-12-27 13:26 UTC, accepted 2026-12-27 13:30 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_p244g_ctrl_power.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 13:02 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_p244g_ctrl_power`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_p244g_ctrl_power

namespace GP2aLowerHalf

theorem p244g_ctrl_power (C₁ X₀ σ : ℝ) (hC₁ : 1 ≤ C₁) (hσ₀ : 0 ≤ σ) (hσ : σ < 2 / 5) :
    ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → ∀ (P : Finset ℕ) (M R : ℕ),
      (∀ p ∈ P, p.Prime ∧ Real.sqrt Y < p ∧ (p : ℝ) ≤ Y) → Y ^ (24 / 25 : ℝ) ≤ P.card →
      1 ≤ M → (∀ p ∈ P, (p - 1) ∣ M) → Real.log M ≤ Y ^ σ →
      Y ^ (2 / 5 : ℝ) ≤ R → (R : ℝ) ≤ Y ^ (2 / 5 : ℝ) + 1 →
      CtrlHyp C₁ X₀ Y (Y ^ (-(1 / 100 : ℝ))) P M R ∧
        (ctrlKappa Y (Y ^ (-(1 / 100 : ℝ))) P.card : ℝ) ≤ 7 * Real.log Y ∧
        Real.log (ctrlD Y (Y ^ (-(1 / 100 : ℝ))) P.card M) ≤ Y ^ σ + 7 * Real.log Y ^ 2 := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_p244g_ctrl_power

end GP2aLowerHalf
