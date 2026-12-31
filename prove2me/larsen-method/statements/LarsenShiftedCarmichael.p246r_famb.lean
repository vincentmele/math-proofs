import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246r_famb (y ρ L T₀ X₀ : ℝ) (Nn : ℕ) (Q₀ T : Finset ℕ) (μ : Finset ℕ → ℝ)
    (hQ : ∀ q ∈ Q₀, q.Prime) (hTQ : T ⊆ Q₀) (hne : T.Nonempty) (hsy : (T.card : ℝ) ≤ y ^ ρ)
    (hN : 16 * (y ^ ρ) ^ 2 ≤ (Q₀.card : ℝ)) (hL : 0 < L) (hNn : 0 < Nn) (hT₀ : 0 < T₀)
    (hμlow : ∀ F ⊆ Q₀, 2 * (F.card : ℝ) * T₀ ≤ 3 * L ^ 4 * Q₀.card * μ F)
    (hμmono : ∀ F ⊆ Q₀, 0 ≤ μ F ∧ μ F ≤ T₀)
    (hX₀ : X₀ * (384 * Real.pi ^ 2 * L ^ 4 * y ^ ρ *
      (Real.logb 4 (16 * Real.pi ^ 2 * y ^ ρ) + 1) ^ 2) ≤ T₀)
    (hNnX : 4 / (Nn : ℝ) ^ 2 * T₀ ≤ X₀)
    (χ : DirichletCharacter ℂ (∏ q ∈ T, q))
    (htyp : ‖∑ U ∈ Q₀.powersetCard (2 * T.card), χ ((∏ q ∈ U, q : ℕ) : ZMod (∏ q ∈ T, q))‖ ≤
      (Q₀.card.choose (2 * T.card) : ℝ) / 4)
    (β : ℝ) :
    ∃ (F : Finset ℕ) (η : ℝ), F ⊆ Q₀ ∧ X₀ ≤ μ F ∧ 2 / (Nn : ℝ) ≤ η ∧ X₀ ≤ η ^ 2 * μ F ∧
      ∀ q ∈ F, η ≤ distNearestInt (Complex.arg (χ (q : ZMod (∏ q ∈ T, q))) / (2 * Real.pi) - β) := by
  sorry

end LarsenShiftedCarmichael
