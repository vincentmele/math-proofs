/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.p244f_ctrl_ev`, Prove2Me theorem a13c7b4f-5f9a-5a64-b275-666aefdb4d2e
  https://prove2.me/theorems/a13c7b4f-5f9a-5a64-b275-666aefdb4d2e
Statement by vincentmele, published 2026-12-27 12:59 UTC.
Proof used: accepted submission 025eb026-613d-4e45-9be6-f7ea733ef8d0 by vincentmele,
  submitted 2026-12-27 13:11 UTC, accepted 2026-12-27 13:17 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_p244f_ctrl_ev.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 12:59 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_p244f_ctrl_ev`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_p244f_ctrl_ev

namespace GP2aLowerHalf

theorem p244f_ctrl_ev (C₁ X₀ γ Cm B a a' : ℝ) (hγ : 0 < γ) (hCm : 1 ≤ Cm) (hB : 2 < B)
    (ha : B - 1 < a) (haa' : a ≤ a') :
    ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → ∀ (P : Finset ℕ) (M R : ℕ),
      (∀ p ∈ P, p.Prime ∧ Real.sqrt Y < p ∧ (p : ℝ) ≤ Y) → Y ^ (1 / 2 + 3 * γ) ≤ (P.card : ℝ) →
      1 ≤ M → (∀ p ∈ P, (p - 1) ∣ M) → Real.log (M : ℝ) ≤ Cm * Real.log Y ^ B →
      Real.log Y ^ a ≤ (R : ℝ) → (R : ℝ) ≤ Real.log Y ^ a' →
      CtrlHyp C₁ X₀ Y (Y ^ (-γ)) P M R ∧ (ctrlKappa Y (Y ^ (-γ)) P.card : ℝ) ≤ 7 * Real.log Y ∧
        Real.log (ctrlD Y (Y ^ (-γ)) P.card M) ≤ (Cm + 7) * Real.log Y ^ B := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_p244f_ctrl_ev

end GP2aLowerHalf
