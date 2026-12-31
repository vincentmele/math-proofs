import Mathlib

namespace LarsenShiftedCarmichael

theorem p246t_refl (n r1 r2 m : ℕ) (hn : r1 + 2 * r2 = n) (s : ℂ) (hs : ∀ k : ℤ, s ≠ (k : ℂ)) :
    (Complex.Gammaℝ (1 - s) ^ r1 * Complex.Gammaℂ (1 - s) ^ r2) /
        (Complex.Gammaℝ s ^ r1 * Complex.Gammaℂ s ^ r2) =
      Complex.exp ((n : ℂ) * ((Real.log (2 * Real.pi) : ℝ) : ℂ) * s) *
          (∏ j ∈ Finset.range m, (s + (j : ℂ))) ^ n /
        (Complex.Gamma (s + (m : ℂ)) ^ n * (2 * Complex.cos ((Real.pi : ℂ) * s / 2)) ^ r1 *
          (2 * Complex.sin ((Real.pi : ℂ) * s)) ^ r2) := by
  sorry

end LarsenShiftedCarmichael
