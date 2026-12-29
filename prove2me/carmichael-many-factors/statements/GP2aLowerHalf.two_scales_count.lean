import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2

namespace GP2aLowerHalf

theorem two_scales_count (hGRH : ABCarmichael.GRHStatement) :
    ∃ C₁ X₀ : ℝ, 1 ≤ C₁ ∧ ∀ (Y η : ℝ) (P : Finset ℕ) (M R : ℕ), CtrlHyp C₁ X₀ Y η P M R →
      ∀ (P₁ : Finset ℕ) (m₁ : ℕ), (∀ p ∈ P₁, p.Prime ∧ Y < p ∧ (p - 1) ∣ M ∧ ¬ p ∣ M) →
        1 ≤ m₁ → m₁ ≤ P₁.card →
        ∃ S : Finset ℕ, ∃ L' : ℕ, 1 ≤ L' ∧ (L' : ℝ) ≤ ctrlD Y η P.card M ∧
          (P₁.card.choose m₁ : ℝ) * ctrlBound Y η P.card M R ≤ (S.card : ℝ) ∧
          ∀ n ∈ S, ABCarmichael.IsABCarmichael 1 1 n ∧ n.primeFactors.card = m₁ + R ∧
            (n.primeFactors ∩ P₁).card = m₁ ∧ (∀ p : ℕ, p ∈ n.primeFactors → p ∉ P₁ → (p : ℝ) ≤ Y) ∧
            (n : ℝ) ≤ ((P₁.sup id : ℕ) : ℝ) ^ m₁ * Y ^ R ∧ carmLambda n ∣ L' := by
  sorry

end GP2aLowerHalf
