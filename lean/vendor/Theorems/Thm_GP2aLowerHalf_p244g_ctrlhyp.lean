/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.p244g_ctrlhyp`, Prove2Me theorem e0f613f2-c8fd-59d5-b802-08894c327a02
  https://prove2.me/theorems/e0f613f2-c8fd-59d5-b802-08894c327a02
Statement by vincentmele, published 2026-12-27 13:02 UTC.
Proof used: accepted submission c6e0c0ee-11f0-4f17-af43-fccbb3abf9c0 by vincentmele,
  submitted 2026-12-27 13:17 UTC, accepted 2026-12-27 13:19 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_p244g_ctrlhyp.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 13:02 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_p244g_ctrlhyp`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_p244g_ctrlhyp

namespace GP2aLowerHalf

theorem p244g_ctrlhyp (C₁ X₀ γ Y W : ℝ) (P : Finset ℕ) (M R : ℕ)
    (hC₁ : 1 ≤ C₁) (hγ : 0 < γ) (hY : max X₀ 16 ≤ Y) (hL40 : 40 ≤ Real.log Y) (hη : Y ^ (-γ) ≤ 1 / 4)
    (hgl : Real.log 3 ≤ γ * Real.log Y)
    (hP : ∀ p ∈ P, p.Prime ∧ Real.sqrt Y < p ∧ (p : ℝ) ≤ Y) (hM : 1 ≤ M) (hPM : ∀ p ∈ P, (p - 1) ∣ M)
    (hW : Real.log M ≤ W)
    (c1 : 21 * Real.log Y + 2 * W / Real.log Y ≤ Y ^ (-γ) * P.card)
    (c2a : 10 ^ 4 * C₁ * Real.sqrt Y * Real.log Y ^ 2 * (Real.log 3 + W + 7 * Real.log Y ^ 2) ≤
      (Y ^ (-γ)) ^ 2 * P.card)
    (c2b : 882 * Real.log Y ^ 3 ≤ Y) (c2c : 854 * Real.log Y * W ≤ Y)
    (c3a : 14 * Real.log Y ≤ R)
    (c3b : (R : ℝ) ≤ Y ^ (-γ) * (P.card - 21 * Real.log Y - 2 * W / Real.log Y))
    (c3c : 4 * (21 * Real.log Y + 2 * W / Real.log Y) * R ≤
      0.18 * (P.card - 21 * Real.log Y - 2 * W / Real.log Y))
    (c3d : (R : ℝ) ^ 2 ≤ 5 * (Y ^ (-γ)) ^ 2 * (P.card - 21 * Real.log Y - 2 * W / Real.log Y))
    (c4 : Real.log (40 * Real.exp 2 * (7 * Real.log Y + 1)) + (W + 7 * Real.log Y ^ 2) +
        1 / 2 * Real.log R ≤
      (3 / 4 * R - 7 * Real.log Y / 2 - 1) * (γ * Real.log Y - Real.log 3)) :
    CtrlHyp C₁ X₀ Y (Y ^ (-γ)) P M R ∧ (ctrlKappa Y (Y ^ (-γ)) P.card : ℝ) ≤ 7 * Real.log Y ∧
      Real.log (ctrlD Y (Y ^ (-γ)) P.card M) ≤ W + 7 * Real.log Y ^ 2 := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_p244g_ctrlhyp

end GP2aLowerHalf
