/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.p244g_count`, Prove2Me theorem 7c112bc5-958a-5a6c-9573-5eb3c6c1c899
  https://prove2.me/theorems/7c112bc5-958a-5a6c-9573-5eb3c6c1c899
Statement by vincentmele, published 2026-12-27 13:01 UTC.
Proof used: accepted submission 006bc82e-4e94-4bdd-a2f4-831f430ef1f0 by vincentmele,
  submitted 2026-12-27 13:55 UTC, accepted 2026-12-27 13:59 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_p244g_count.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 13:01 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_p244g_count`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_p244g_count

namespace GP2aLowerHalf

theorem p244g_count (hGRH : ABCarmichael.GRHStatement) :
    ∃ C₁ X₀ : ℝ, 1 ≤ C₁ ∧ ∀ (Y η : ℝ) (P : Finset ℕ) (M R : ℕ), CtrlHyp C₁ X₀ Y η P M R →
      ∀ (P₁ : Finset ℕ) (m₁ : ℕ), (∀ p ∈ P₁, p.Prime ∧ Y < p ∧ (p - 1) ∣ M ∧ ¬ p ∣ M) →
        1 ≤ m₁ → 2 * m₁ ≤ P₁.card →
        ∀ x β Y₁ K W : ℝ, (∀ p ∈ P₁, (p : ℝ) ≤ Y₁) → Y₁ ^ m₁ * Y ^ R ≤ x →
          (ctrlKappa Y η P.card : ℝ) ≤ K → Real.log (ctrlD Y η P.card M) ≤ W → W ≤ β * Real.log x →
          Real.exp (m₁ * Real.log (P₁.card / (2 * m₁)) -
              (Real.log 10 + W + Real.log (K + 1) + Real.log R / 2)) ≤
            carmichaelCountFlat (m₁ + R) x β := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_p244g_count

end GP2aLowerHalf
