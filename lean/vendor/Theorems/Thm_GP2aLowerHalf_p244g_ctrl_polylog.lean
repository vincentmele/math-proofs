/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.p244g_ctrl_polylog`, Prove2Me theorem 2c5c9f6c-f57f-59be-ae35-f54d8876f2e7
  https://prove2.me/theorems/2c5c9f6c-f57f-59be-ae35-f54d8876f2e7
Statement by vincentmele, published 2026-12-27 13:02 UTC.
Proof used: accepted submission e74be09b-2b6c-46a6-8f31-070e0ea651f1 by vincentmele,
  submitted 2026-12-27 13:24 UTC, accepted 2026-12-27 13:27 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_p244g_ctrl_polylog.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 13:02 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_p244g_ctrl_polylog`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_p244g_ctrl_polylog

namespace GP2aLowerHalf

theorem p244g_ctrl_polylog (C₁ X₀ γ C B ρ : ℝ) (hC₁ : 1 ≤ C₁) (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1 / 4)
    (hC : 0 ≤ C) (hB : 1 < B) (hρ : 1 < ρ) (hρB : B < ρ + 1) :
    ∃ ℓ₀ : ℝ, ∀ Y : ℝ, 0 < Y → ℓ₀ ≤ Real.log Y → ∀ (P : Finset ℕ) (M R : ℕ),
      (∀ p ∈ P, p.Prime ∧ Real.sqrt Y < p ∧ (p : ℝ) ≤ Y) → Y ^ (1 / 2 + 3 * γ) ≤ P.card →
      1 ≤ M → (∀ p ∈ P, (p - 1) ∣ M) → Real.log M ≤ C * Real.log Y ^ B →
      Real.log Y ^ ρ ≤ R → (R : ℝ) ≤ Real.log Y ^ ρ + 1 →
      CtrlHyp C₁ X₀ Y (Y ^ (-γ)) P M R ∧ (ctrlKappa Y (Y ^ (-γ)) P.card : ℝ) ≤ 7 * Real.log Y ∧
        Real.log (ctrlD Y (Y ^ (-γ)) P.card M) ≤ C * Real.log Y ^ B + 7 * Real.log Y ^ 2 := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_p244g_ctrl_polylog

end GP2aLowerHalf
