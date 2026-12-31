import Mathlib

namespace LarsenShiftedCarmichael

theorem p246l_l6unique :
    ∃ c₅ K : ℝ, 0 < c₅ ∧ 0 ≤ K ∧
      ∀ (q q' : ℕ) [NeZero q] [NeZero q'] (χ : DirichletCharacter ℂ q)
        (χ' : DirichletCharacter ℂ q'), χ.IsPrimitive → χ'.IsPrimitive → χ ≠ 1 → χ' ≠ 1 →
        ∀ β β' : ℝ, DirichletCharacter.LFunction χ (β : ℂ) = 0 →
          DirichletCharacter.LFunction χ' (β' : ℂ) = 0 →
          1 - c₅ / (Real.log ((q : ℝ) * q') + K) ≤ β →
          1 - c₅ / (Real.log ((q : ℝ) * q') + K) ≤ β' → q = q' := by
  sorry

end LarsenShiftedCarmichael
