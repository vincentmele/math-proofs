import Mathlib

namespace LarsenShiftedCarmichael

theorem p246o_perron (x κ : ℝ) (hx : 0 < x) (hκ : 1 < κ) :
    ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * (x - n) : ℝ) : ℂ) =
      ((x / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, (x : ℂ) ^ ((κ : ℂ) + t * Complex.I) /
          (((κ : ℂ) + t * Complex.I) * ((κ : ℂ) + t * Complex.I + 1) *
            riemannZeta ((κ : ℂ) + t * Complex.I)) := by
  sorry

end LarsenShiftedCarmichael
