import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3

namespace LarsenShiftedCarmichael

theorem p246f_pair (K₁ K₂ : Finset ℕ) (E₁ : ℕ → Finset ℕ) (E₂ : ℕ → Finset ℕ) (e₁ e₂ : ℝ)
    (hE₁ : ∀ k₁ ∈ K₁, ((E₁ k₁ ∩ K₂).card : ℝ) ≤ e₁) (hE₂ : ∀ k₂ ∈ K₂, ((E₂ k₂ ∩ K₁).card : ℝ) ≤ e₂)
    (hbig : (K₁.card : ℝ) * e₁ + (K₂.card : ℝ) * e₂ < (K₁.card : ℝ) * K₂.card) :
    ∃ k₁ ∈ K₁, ∃ k₂ ∈ K₂, k₂ ∉ E₁ k₁ ∧ k₁ ∉ E₂ k₂ := by
  sorry

end LarsenShiftedCarmichael
