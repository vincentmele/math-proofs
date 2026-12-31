import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246r_pm_basic {α : Type*} [DecidableEq α] (Γ : Finset α) (p : α → ℝ) :
    ∑ S ∈ Γ.powerset, (∏ a ∈ Γ, if a ∈ S then p a else 1 - p a) = 1 ∧
    ∀ (B : Finset α), B ⊆ Γ → ∀ (g : Finset α → ℝ), (∀ S, g S = g (S \ B)) →
      ∑ S ∈ Γ.powerset, (∏ a ∈ Γ, if a ∈ S then p a else 1 - p a) * (if B ⊆ S then g S else 0) =
        (∏ a ∈ B, p a) * ∑ S ∈ Γ.powerset, (∏ a ∈ Γ, if a ∈ S then p a else 1 - p a) * g S := by
  sorry

end LarsenShiftedCarmichael
