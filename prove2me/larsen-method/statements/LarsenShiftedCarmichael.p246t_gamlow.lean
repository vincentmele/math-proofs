import Mathlib

namespace LarsenShiftedCarmichael

theorem p246t_gamlow :
    (∀ x y : ℝ, 1 ≤ x → x ≤ 3 / 2 → 1 / 2 ≤ |y| →
      Real.pi * (1 / 4 + y ^ 2) / Real.cosh (Real.pi * y) ≤
        ‖Complex.Gamma ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 * (9 / 4 + y ^ 2) ^ (3 / 2 - x) *
          Real.exp (6 * (3 / 2 - x) / y ^ 2)) ∧
    (∀ x y : ℝ, 5 / 4 ≤ x → x ≤ 3 / 2 → |y| ≤ 1 / 2 →
      1 / 400 ≤ ‖Complex.Gamma ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2) := by
  sorry

end LarsenShiftedCarmichael
