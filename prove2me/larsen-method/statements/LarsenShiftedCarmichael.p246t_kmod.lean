import Mathlib

namespace LarsenShiftedCarmichael

theorem p246t_kmod (n r1 r2 m : ℕ) (hn : r1 + 2 * r2 = n) (hn2 : 2 ≤ n) (σ : ℝ)
    (hx : 2 * (n : ℝ) * (3 / 2 - (σ + (m : ℝ))) = 1)
    (hcos : 1 / 16 ≤ Real.cos (Real.pi * σ / 2) ^ 2) (hsin : 1 / 4 ≤ Real.sin (Real.pi * σ) ^ 2)
    (t : ℝ) :
    (1 / 2 ≤ |t| →
      (Real.pi * (1 / 4 + t ^ 2)) ^ n ≤
        8 ^ r1 * Real.sqrt (9 / 4 + t ^ 2) * Real.exp (3 / t ^ 2) *
          (‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I + (m : ℂ))‖ ^ (2 * n) *
            ‖2 * Complex.cos ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I) / 2)‖ ^ (2 * r1) *
            ‖2 * Complex.sin ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * r2))) ∧
    (|t| ≤ 1 / 2 →
      1 ≤ 400 ^ n * 4 ^ r1 *
          (‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I + (m : ℂ))‖ ^ (2 * n) *
            ‖2 * Complex.cos ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I) / 2)‖ ^ (2 * r1) *
            ‖2 * Complex.sin ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * r2))) := by
  sorry

end LarsenShiftedCarmichael
