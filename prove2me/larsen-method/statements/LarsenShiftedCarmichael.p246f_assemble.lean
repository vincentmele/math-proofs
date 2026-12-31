import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3

namespace LarsenShiftedCarmichael

open Classical in
theorem p246f_assemble (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : b ≠ 0) (m q₀ : ℕ) (hm : 0 < m) (hq₀ : 0 < q₀)
    (a₀ : ℤ) (ℓ₀ : ℕ) (hpar : a = -1 → Even ℓ₀)
    (L₁ L₂ k₁ k₂ τ : ℕ) (hk₁ : Nat.Coprime k₁ L₁) (hk₂ : Nat.Coprime k₂ L₂)
    (hτ₁ : (m : ℤ) * τ ≡ b [ZMOD ((k₁ * L₁ : ℕ) : ℤ)]) (hτ₂ : (m : ℤ) * τ ≡ b [ZMOD ((k₂ * L₂ : ℕ) : ℤ)])
    (C₁ C₂ : Finset ℕ) (hC : Disjoint C₁ C₂)
    (hC₁ : ∀ p ∈ C₁, p.Prime ∧ b.natAbs < p ∧ m < p ∧ q₀ < p ∧ 2 < p ∧ (p : ℤ) ≡ a₀ [ZMOD q₀] ∧
      ∃ d : ℕ, d ∣ L₁ ∧ (p : ℤ) = d * k₁ + a)
    (hC₂ : ∀ p ∈ C₂, p.Prime ∧ b.natAbs < p ∧ m < p ∧ q₀ < p ∧ 2 < p ∧ (p : ℤ) ≡ a₀ [ZMOD q₀] ∧
      ∃ d : ℕ, d ∣ L₂ ∧ (p : ℤ) = d * k₂ + a)
    (A₁ A₂ : Finset ℕ) (hA₁ : A₁ ⊆ C₁) (hA₂ : A₂ ⊆ C₂)
    (hA₁L : (∏ p ∈ A₁, p) ≡ 1 [MOD L₁] ∧ (∏ p ∈ A₁, p) ≡ τ [MOD L₂] ∧ A₁.card ≡ 2 [MOD ℓ₀])
    (hA₂L : (∏ p ∈ A₂, p) ≡ τ [MOD L₁] ∧ (∏ p ∈ A₂, p) ≡ 1 [MOD L₂] ∧ A₂.card ≡ 0 [MOD ℓ₀])
    (Z₁ Z₂ : Finset (Finset ℕ))
    (hZ₁ : ∀ T ∈ Z₁, T ⊆ C₁ \ A₁ ∧ (∏ p ∈ T, p) ≡ 1 [MOD L₁ * L₂] ∧
      (∏ p ∈ A₁, p) * (∏ p ∈ T, p) ≡ τ [MOD k₂] ∧ T.card ≡ 0 [MOD ℓ₀])
    (hZ₂ : ∀ T ∈ Z₂, T ⊆ C₂ \ A₂ ∧ (∏ p ∈ T, p) ≡ 1 [MOD L₁ * L₂] ∧
      (∏ p ∈ A₂, p) * (∏ p ∈ T, p) ≡ τ [MOD k₁] ∧ T.card ≡ 0 [MOD ℓ₀])
    (X : ℝ) (hX : ∀ T₁ ∈ Z₁, ∀ T₂ ∈ Z₂, ((∏ p ∈ A₁ ∪ A₂ ∪ T₁ ∪ T₂, p : ℕ) : ℝ) ≤ X) :
    ((Z₁.card * Z₂.card : ℕ) : ℝ) ≤ (seedCount a b m q₀ a₀ ℓ₀ X : ℝ) := by
  sorry

end LarsenShiftedCarmichael
