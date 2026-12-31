import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3

namespace LarsenShiftedCarmichael

open Classical in
theorem p246d_pool (ℓ₀ : ℕ) (hℓ₀ : 0 < ℓ₀) (w : ℕ) (hw : ∃ u : ℕ, w ≡ 2 * u [MOD ℓ₀])
    (γ : ℝ) (hγ : 0 < γ) :
    ∃ l₀ : ℕ, ∀ (Q₁ Q₂ C : Finset ℕ),
      (∀ q ∈ Q₁ ∪ Q₂, q.Prime ∧ Odd ((q - 1) / 2) ∧ Nat.Coprime ((q - 1) / 2) ℓ₀) →
      Disjoint Q₁ Q₂ → (∀ q₁ ∈ Q₁, ∀ q₂ ∈ Q₂, Nat.Coprime ((q₁ - 1) / 2) ((q₂ - 1) / 2)) →
      l₀ ≤ carLam (∏ q ∈ Q₁ ∪ Q₂, q) →
      Real.log ((∏ q ∈ Q₁ ∪ Q₂, q : ℕ) : ℝ) ≤ (carLam (∏ q ∈ Q₁ ∪ Q₂, q) : ℝ) / (4 * ℓ₀) →
      (∀ p ∈ C, p.Prime ∧ Nat.Coprime p (∏ q ∈ Q₁ ∪ Q₂, q)) →
      carLam (∏ q ∈ Q₁ ∪ Q₂, q) ^ 10 ≤ C.card →
      (∀ χ : DirichletCharacter ℂ (∏ q ∈ Q₂, q), χ ≠ 1 → Odd (orderOf χ) →
          (((C.filter fun p : ℕ => χ (p : ZMod (∏ q ∈ Q₂, q)) = 1).card : ℕ) : ℝ) ≤ (C.card : ℝ) / 4) →
      ((((C.powersetCard (carLam (∏ q ∈ Q₁ ∪ Q₂, q) ^ 10)).filter fun T =>
          ¬ ∀ sq : ℕ, IsSquare (sq : ZMod (∏ q ∈ Q₂, q)) → Nat.Coprime sq (∏ q ∈ Q₂, q) →
            ∃ A ∈ T.powerset, (1 / 2 - γ) * (T.card : ℝ) ≤ (A.card : ℝ) ∧ A.card ≡ w [MOD ℓ₀] ∧
              (∏ p ∈ A, p) ≡ 1 [MOD ∏ q ∈ Q₁, q] ∧ (∏ p ∈ A, p) ≡ sq [MOD ∏ q ∈ Q₂, q]).card : ℕ) : ℝ) ≤
        Real.exp (-((carLam (∏ q ∈ Q₁ ∪ Q₂, q) ^ 10 : ℕ) : ℝ) / 32) *
          ((C.powersetCard (carLam (∏ q ∈ Q₁ ∪ Q₂, q) ^ 10)).card : ℝ) := by
  sorry

end LarsenShiftedCarmichael
