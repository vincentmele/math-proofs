import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246z_quad_amplify (𝔅 : Finset ℕ) (h𝔅 : ∀ B ∈ 𝔅, Odd B ∧ Squarefree B) (M : ℕ) (hM : ∀ B ∈ 𝔅, B ≤ M)
    (w : ℕ → ℝ) (hw : ∀ B ∈ 𝔅, 0 ≤ w B) (hW : 0 < ∑ B ∈ 𝔅, w B) (𝒬 : Finset ℕ) (Y₀ t j : ℕ)
    (h𝒬 : ∀ q ∈ 𝒬, Odd q ∧ q ≤ Y₀ ∧ ArithmeticFunction.cardFactors q ≤ t)
    (ε₀ : ℝ) (hjε : (j : ℝ) * ε₀ ≤ 1 / 4)
    (hbad : ∀ q ∈ 𝒬, ∑ B ∈ 𝔅.filter (fun B : ℕ => jacobiSym (B : ℤ) q ≠ 1), w B ≤ ε₀ * ∑ B ∈ 𝔅, w B) :
    ((𝒬.card.choose j : ℕ) : ℝ) ≤ ((j * t + 1 : ℕ) : ℝ) ^ (t * j) *
      (4 * ((Y₀ : ℝ) ^ j + 1) * (∑ B ∈ 𝔅, w B ^ 2) / (∑ B ∈ 𝔅, w B) ^ 2 + 16 * (M : ℝ) ^ 2) := by
  sorry

end LarsenShiftedCarmichael
