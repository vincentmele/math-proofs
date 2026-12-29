import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2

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
  sorry

end GP2aLowerHalf
