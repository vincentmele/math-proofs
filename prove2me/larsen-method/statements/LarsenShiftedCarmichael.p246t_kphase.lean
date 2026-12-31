import Mathlib

namespace LarsenShiftedCarmichael

theorem p246t_kphase (n r1 r2 m : ℕ) (hn : r1 + 2 * r2 = n) (σ t : ℝ)
    (hx0 : 0 < σ + (m : ℝ)) (hx1 : σ + (m : ℝ) ≤ 3 / 2)
    (hcos : 1 / 16 ≤ Real.cos (Real.pi * σ / 2) ^ 2) (hsin : 1 / 4 ≤ Real.sin (Real.pi * σ) ^ 2)
    (ht : 1 ≤ t) :
    ‖(n : ℂ) * ((Real.log (2 * Real.pi) : ℝ) : ℂ)
        - (n : ℂ) * Complex.digamma ((σ : ℂ) + (t : ℂ) * Complex.I + (m : ℂ))
        + (r1 : ℂ) * ((Real.pi : ℂ) / 2) *
            (Complex.sin ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I) / 2) /
              Complex.cos ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I) / 2))
        - (r2 : ℂ) * (Real.pi : ℂ) *
            (Complex.cos ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)) /
              Complex.sin ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)))
        + (n : ℂ) * ((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ)‖ ≤ 12 * (n : ℝ) / t := by
  sorry

end LarsenShiftedCarmichael
