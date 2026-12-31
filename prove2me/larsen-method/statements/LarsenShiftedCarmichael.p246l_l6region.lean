import Mathlib

namespace LarsenShiftedCarmichael

theorem p246l_l6region :
    ∃ c' c₁ c₂ C : ℝ, 0 < c' ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < C ∧
      (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (β : ℝ),
        1 - c' / Real.log ((q : ℝ) * 2) ≤ β → β < 1 →
          DirichletCharacter.LFunction χ (β : ℂ) = 0 → χ ≠ 1 ∧ χ.IsQuadratic) ∧
      (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (N : ℕ), 2 ≤ N →
        (q : ℝ) ≤ Real.exp (c₂ * Real.sqrt (Real.log N)) → ∀ T : ℝ,
        (∀ β : ℝ, 1 - c' / Real.log ((q : ℝ) * 2) ≤ β → β < 1 →
          DirichletCharacter.LFunction χ (β : ℂ) = 0 → β ≤ T) →
          ‖(∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q)) -
              (if χ = 1 then (N : ℂ) else 0)‖
            ≤ C * N * Real.exp (-c₁ * Real.sqrt (Real.log N)) + 4 * (N : ℝ) ^ T) := by
  sorry

end LarsenShiftedCarmichael
