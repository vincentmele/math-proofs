import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem lemma_7_5_janson {α ι : Type*} [DecidableEq α] (Γ : Finset α) (F : Finset ι) (A : ι → Finset α)
    (ℓ D : ℕ) (hA : ∀ q ∈ F, A q ⊆ Γ ∧ (A q).card = ℓ)
    (hD : ∀ g ∈ Γ, (F.filter fun q => g ∈ A q).card ≤ D) :
    ((Γ.powerset.filter fun Γ' =>
          ((F.filter fun q => A q ⊆ Γ').card : ℝ) ≤ (F.card : ℝ) / 2 ^ ℓ / 2).card : ℝ) /
        2 ^ Γ.card ≤
      Real.exp (-((F.card : ℝ) / 2 ^ ℓ) / (8 * ℓ * D)) := by
  sorry

end LarsenShiftedCarmichael
