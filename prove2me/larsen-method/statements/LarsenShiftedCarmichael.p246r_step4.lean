import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246r_step4 (Q₁ Q₂ : Finset ℕ) (hQ : ∀ q ∈ Q₁ ∪ Q₂, q.Prime) (hdisj : Disjoint Q₁ Q₂)
    (R V₀ : ℝ) (N : ℕ) (hN : 1 ≤ N)
    (H : ∀ T ⊆ Q₁, T.Nonempty → (T.card : ℝ) ≤ R → ∀ (d : ℕ), d = ∏ q ∈ T, q →
      ∀ χ₁ : DirichletCharacter ℂ d, χ₁.IsPrimitive → ∀ k : ℕ, k < N → ∃ η : ℝ, 2 / N ≤ η ∧
        V₀ ≤ η ^ 2 * ((Q₂.filter fun q : ℕ =>
          η ≤ distNearestInt (Complex.arg (χ₁ (q : ZMod d)) / (2 * Real.pi) - k / N)).card : ℝ)) :
    ∀ S ⊆ Q₁, (S.card : ℝ) ≤ R → ∀ χ : DirichletCharacter ℂ (∏ q ∈ S, q), χ ≠ 1 → ∀ β : ℝ,
      V₀ / 4 ≤ ∑ q ∈ Q₂, distNearestInt (Complex.arg (χ (q : ZMod (∏ q ∈ S, q))) / (2 * Real.pi) - β) ^ 2 := by
  sorry

end LarsenShiftedCarmichael
