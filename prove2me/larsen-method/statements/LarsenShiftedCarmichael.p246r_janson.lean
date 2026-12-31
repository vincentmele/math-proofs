import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246r_janson {α ι : Type*} [DecidableEq α] [DecidableEq ι] (Γ : Finset α) (p : α → ℝ)
    (hp : ∀ a ∈ Γ, 0 ≤ p a ∧ p a ≤ 1) (F : Finset ι) (A : ι → Finset α) (hA : ∀ q ∈ F, A q ⊆ Γ)
    (μ Δ : ℝ) (hμ : μ = ∑ q ∈ F, ∏ a ∈ A q, p a)
    (hΔ : Δ = ∑ q ∈ F, ∑ q' ∈ F,
      if q = q' ∨ ¬ Disjoint (A q) (A q') then ∏ a ∈ A q ∪ A q', p a else 0) :
    ∑ S ∈ Γ.powerset.filter (fun S => ((F.filter fun q => A q ⊆ S).card : ℝ) ≤ μ / 2),
        (∏ a ∈ Γ, if a ∈ S then p a else 1 - p a) ≤ Real.exp (-(μ ^ 2 / (8 * Δ))) := by
  sorry

end LarsenShiftedCarmichael
