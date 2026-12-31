import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246r_qsplit (y R X₁ : ℝ) (hy : 1 ≤ y) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ (q : ℝ) ≤ y)
    (ℓ m Nn : ℕ) (hℓ : 1 ≤ ℓ) (hA : ∀ q ∈ Q, ((q - 1) / 2).primeFactors.card = ℓ)
    (hm : ∀ g, (Q.filter fun q => g ∈ ((q - 1) / 2).primeFactors).card ≤ m) (hNn : 1 ≤ Nn)
    (Hfar : ∀ T ⊆ Q, T.Nonempty → (T.card : ℝ) ≤ R →
      ∀ χ₁ : DirichletCharacter ℂ (∏ q ∈ T, q), χ₁.IsPrimitive → ∀ j : ℕ, j < Nn →
        ∃ (η : ℝ) (F : Finset ℕ), 2 / (Nn : ℝ) ≤ η ∧ F ⊆ Q ∧
          (∀ q ∈ F, η ≤ distNearestInt (Complex.arg (χ₁ (q : ZMod (∏ q ∈ T, q))) / (2 * Real.pi) -
            j / (Nn : ℝ))) ∧
          X₁ ≤ (F.card : ℝ) ∧ X₁ ≤ η ^ 2 * (F.card : ℝ))
    (hQX : X₁ ≤ (Q.card : ℝ))
    (hsum : 2 * (((Q.card : ℝ) + 1) ^ ⌊R⌋₊ * y ^ ⌊R⌋₊ * Nn + 1) *
      Real.exp (-(X₁ / 2 ^ ℓ) / (8 * ℓ * m)) < 1) :
    ∃ Q₁ Q₂ : Finset ℕ, Q₁ ⊆ Q ∧ Q₂ ⊆ Q ∧ Disjoint Q₁ Q₂ ∧
      (∀ q₁ ∈ Q₁, ∀ q₂ ∈ Q₂, Disjoint ((q₁ - 1) / 2).primeFactors ((q₂ - 1) / 2).primeFactors) ∧
      (Q.card : ℝ) / 2 ^ ℓ / 2 < Q₁.card ∧ (Q.card : ℝ) / 2 ^ ℓ / 2 < Q₂.card ∧
      (∀ S ⊆ Q₁, (S.card : ℝ) ≤ R → ∀ χ : DirichletCharacter ℂ (∏ q ∈ S, q), χ ≠ 1 → ∀ β : ℝ,
        X₁ / 2 ^ (ℓ + 3) ≤ ∑ q ∈ Q₂, distNearestInt (Complex.arg (χ (q : ZMod (∏ q ∈ S, q))) /
          (2 * Real.pi) - β) ^ 2) ∧
      (∀ S ⊆ Q₂, (S.card : ℝ) ≤ R → ∀ χ : DirichletCharacter ℂ (∏ q ∈ S, q), χ ≠ 1 → ∀ β : ℝ,
        X₁ / 2 ^ (ℓ + 3) ≤ ∑ q ∈ Q₁, distNearestInt (Complex.arg (χ (q : ZMod (∏ q ∈ S, q))) /
          (2 * Real.pi) - β) ^ 2) := by
  sorry

end LarsenShiftedCarmichael
