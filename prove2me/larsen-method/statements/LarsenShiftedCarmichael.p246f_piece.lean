import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3

namespace LarsenShiftedCarmichael

open Classical in
theorem p246f_piece (ℓ₀ : ℕ) (hℓ₀ : 0 < ℓ₀) (w : ℕ) (hw : ∃ u : ℕ, w ≡ 2 * u [MOD ℓ₀]) :
    ∃ l₀ : ℕ, ∀ (Q₁ Q₂ C : Finset ℕ) (k τ Hmax : ℕ) (Bf : Finset ℕ → Finset ℕ),
      (∀ q ∈ Q₁ ∪ Q₂, q.Prime ∧ Odd ((q - 1) / 2) ∧ Nat.Coprime ((q - 1) / 2) ℓ₀) →
      Disjoint Q₁ Q₂ → (∀ q₁ ∈ Q₁, ∀ q₂ ∈ Q₂, Nat.Coprime ((q₁ - 1) / 2) ((q₂ - 1) / 2)) →
      l₀ ≤ carLam (∏ q ∈ Q₁ ∪ Q₂, q) →
      Real.log ((∏ q ∈ Q₁ ∪ Q₂, q : ℕ) : ℝ) ≤ (carLam (∏ q ∈ Q₁ ∪ Q₂, q) : ℝ) / (4 * ℓ₀) →
      (∀ p ∈ C, p.Prime ∧ Nat.Coprime p (∏ q ∈ Q₁ ∪ Q₂, q)) →
      carLam (∏ q ∈ Q₁ ∪ Q₂, q) ^ 10 ≤ C.card →
      (∀ χ : DirichletCharacter ℂ (∏ q ∈ Q₂, q), χ ≠ 1 → Odd (orderOf χ) →
          (((C.filter fun p : ℕ => χ (p : ZMod (∏ q ∈ Q₂, q)) = 1).card : ℕ) : ℝ) ≤ (C.card : ℝ) / 4) →
      (∀ T ∈ C.powersetCard (carLam (∏ q ∈ Q₁ ∪ Q₂, q) ^ 10), Bf T ⊆ T ∧
        (∏ p ∈ Bf T, p) ≡ 1 [MOD ∏ q ∈ Q₁ ∪ Q₂, q] ∧ (Bf T).card ≡ 0 [MOD ℓ₀]) →
      IsSquare ((τ : ℕ) : ZMod (∏ q ∈ Q₂, q)) → Nat.Coprime τ (∏ q ∈ Q₂, q) → Nat.Coprime τ k →
      (∀ A ⊆ C, A.card ≤ carLam (∏ q ∈ Q₁ ∪ Q₂, q) ^ 10 → ∀ τ' : ℕ, Nat.Coprime τ' k →
        ∃ s < Hmax, ∃ T : Fin s → Finset ℕ,
          (∀ i, T i ∈ C.powersetCard (carLam (∏ q ∈ Q₁ ∪ Q₂, q) ^ 10)) ∧
          (∀ i i', i ≠ i' → Disjoint (T i) (T i')) ∧ (∀ i, Disjoint (T i) A) ∧
          ∃ mo : ℕ, Odd mo ∧ ((∏ p ∈ A, p) * ∏ i, ∏ p ∈ Bf (T i), p) ^ mo ≡ τ' ^ mo [MOD k]) →
      ∃ A' ⊆ C, A'.card ≤ Hmax * carLam (∏ q ∈ Q₁ ∪ Q₂, q) ^ 10 ∧
        (∏ p ∈ A', p) ≡ 1 [MOD ∏ q ∈ Q₁, q] ∧ (∏ p ∈ A', p) ≡ τ [MOD ∏ q ∈ Q₂, q] ∧
        A'.card ≡ w [MOD ℓ₀] ∧ ∃ mo : ℕ, Odd mo ∧ (∏ p ∈ A', p) ^ mo ≡ τ ^ mo [MOD k] := by
  sorry

end LarsenShiftedCarmichael
