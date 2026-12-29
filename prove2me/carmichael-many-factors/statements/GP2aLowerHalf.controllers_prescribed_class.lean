import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2

namespace GP2aLowerHalf

theorem controllers_prescribed_class (hGRH : ABCarmichael.GRHStatement) :
    ∃ C₁ X₀ : ℝ, 1 ≤ C₁ ∧ ∀ (Y η : ℝ) (P : Finset ℕ) (M R : ℕ), CtrlHyp C₁ X₀ Y η P M R →
      ∃ qs : Fin (ctrlKappa Y η P.card) → ℕ, Function.Injective qs ∧
        (∀ j, (qs j).Prime ∧ 0.55 * Y < qs j ∧ (qs j : ℝ) < 0.95 * Y ∧ ¬ qs j ∣ M) ∧
        ∃ P' : Finset ℕ, P' ⊆ P ∧ (∀ j, qs j ∉ P') ∧ P'.card = ctrlNPrime Y η P.card M ∧
          (ctrlLprime M qs : ℝ) ≤ ctrlD Y η P.card M ∧
          (∀ r ∈ P', Nat.Coprime r (ctrlLprime M qs) ∧ (r - 1) ∣ ctrlLprime M qs) ∧
          (∀ j, Nat.Coprime (qs j) (ctrlLprime M qs) ∧ (qs j - 1) ∣ ctrlLprime M qs) ∧
          ∀ g : ℤ, IsCoprime g (ctrlLprime M qs : ℤ) →
            ctrlBound Y η P.card M R ≤ (ctrlPairCount P' qs (ctrlLprime M qs) g R : ℝ) := by
  sorry

end GP2aLowerHalf
