import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246r_split (Q : Finset ℕ) (A : ℕ → Finset ℕ) (ℓ D : ℕ) (hℓ : 1 ≤ ℓ)
    (hA : ∀ q ∈ Q, (A q).card = ℓ) (hD : ∀ g, (Q.filter fun q => g ∈ A q).card ≤ D)
    (τ : Type) [Fintype τ] (G : τ → Finset ℕ) (hG : ∀ i, G i ⊆ Q)
    (hsum : 2 * Real.exp (-((Q.card : ℝ) / 2 ^ ℓ) / (8 * ℓ * D)) +
      ∑ i, 2 * Real.exp (-(((G i).card : ℝ) / 2 ^ ℓ) / (8 * ℓ * D)) < 1) :
    ∃ Q₁ Q₂ : Finset ℕ, Q₁ ⊆ Q ∧ Q₂ ⊆ Q ∧ Disjoint Q₁ Q₂ ∧
      (∀ q₁ ∈ Q₁, ∀ q₂ ∈ Q₂, Disjoint (A q₁) (A q₂)) ∧
      (Q.card : ℝ) / 2 ^ ℓ / 2 < Q₁.card ∧ (Q.card : ℝ) / 2 ^ ℓ / 2 < Q₂.card ∧
      ∀ i, ((G i).card : ℝ) / 2 ^ ℓ / 2 < ((G i ∩ Q₁).card : ℝ) ∧
        ((G i).card : ℝ) / 2 ^ ℓ / 2 < ((G i ∩ Q₂).card : ℝ) := by
  sorry

end LarsenShiftedCarmichael
