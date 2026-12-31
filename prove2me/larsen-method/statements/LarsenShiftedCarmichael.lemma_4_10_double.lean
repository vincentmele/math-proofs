import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem lemma_4_10_double {α : Type} [DecidableEq α] (U : Finset α) (J' : ℕ) (γ : ℝ) (hγ : 0 < γ)
    (hγ' : γ < 1 / 4) (hJ'U : (1 / 2 + γ) * (J' : ℝ) ≤ (U.card : ℝ) / 2)
    (Z : Finset (Finset α))
    (hZ : ∀ T ∈ Z, T ⊆ U ∧ (1 / 2 - γ) * (J' : ℝ) ≤ (T.card : ℝ) ∧ (T.card : ℝ) ≤ (1 / 2 + γ) * (J' : ℝ))
    (M δ : ℝ) (hM : 0 ≤ M)
    (hgood : (1 - δ) * ((U.powersetCard J').card : ℝ) ≤
      (((U.powersetCard J').filter fun Ps => M ≤ (((Z.filter fun T => T ⊆ Ps).card : ℕ) : ℝ)).card : ℝ)) :
    (1 - δ) * ((U.card.choose ⌈(1 / 2 - γ) * (J' : ℝ)⌉₊ : ℕ) : ℝ) * M / (2 : ℝ) ^ J' ≤ (Z.card : ℝ) := by
  sorry

end LarsenShiftedCarmichael
