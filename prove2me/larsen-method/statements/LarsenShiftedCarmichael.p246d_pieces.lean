import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3

namespace LarsenShiftedCarmichael

theorem p246d_pieces (ℓ₀ : ℕ) (hℓ₀ : 0 < ℓ₀) (w : ℕ) (hw : ∃ u : ℕ, w ≡ 2 * u [MOD ℓ₀])
    (γ : ℝ) (hγ : 0 < γ) :
    ∃ l₀ : ℕ, ∀ (Q₁ Q₂ P : Finset ℕ),
      (∀ q ∈ Q₁ ∪ Q₂, q.Prime ∧ Odd ((q - 1) / 2) ∧ Nat.Coprime ((q - 1) / 2) ℓ₀) →
      Disjoint Q₁ Q₂ → (∀ q₁ ∈ Q₁, ∀ q₂ ∈ Q₂, Nat.Coprime ((q₁ - 1) / 2) ((q₂ - 1) / 2)) →
      l₀ ≤ carLam (∏ q ∈ Q₁ ∪ Q₂, q) →
      Real.log ((∏ q ∈ Q₁ ∪ Q₂, q : ℕ) : ℝ) ≤ (carLam (∏ q ∈ Q₁ ∪ Q₂, q) : ℝ) / (4 * ℓ₀) →
      P.card = carLam (∏ q ∈ Q₁ ∪ Q₂, q) ^ 10 → (∀ p ∈ P, p.Prime ∧ Nat.Coprime p (∏ q ∈ Q₁ ∪ Q₂, q)) →
      (∀ χ : DirichletCharacter ℂ (∏ q ∈ Q₂, q), χ ≠ 1 → Odd (orderOf χ) →
          (((P.filter fun p : ℕ => χ (p : ZMod (∏ q ∈ Q₂, q)) = 1).card : ℕ) : ℝ) ≤ (P.card : ℝ) / 2) →
      ∀ sq : ℕ, IsSquare (sq : ZMod (∏ q ∈ Q₂, q)) → Nat.Coprime sq (∏ q ∈ Q₂, q) →
        ∃ A ∈ P.powerset, (1 / 2 - γ) * (P.card : ℝ) ≤ (A.card : ℝ) ∧ A.card ≡ w [MOD ℓ₀] ∧
          (∏ p ∈ A, p) ≡ 1 [MOD ∏ q ∈ Q₁, q] ∧ (∏ p ∈ A, p) ≡ sq [MOD ∏ q ∈ Q₂, q] := by
  sorry

end LarsenShiftedCarmichael
