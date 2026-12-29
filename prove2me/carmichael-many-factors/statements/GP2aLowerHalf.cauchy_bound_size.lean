import Mathlib

namespace GP2aLowerHalf

theorem cauchy_bound_size (η : ℝ) (hη₀ : 0 < η) (hη₁ : η ≤ 1 / 3) (n' : ℕ) (hn' : 1 ≤ n')
    (κ : ℕ) (z : Fin n' → ℂ) (ζ : Fin κ → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) (hζ : ∀ j, ‖ζ j‖ ≤ 1)
    (hsum : ‖∑ i, z i‖ ≤ 3 * η * n') (ρ : ℝ) (hρ₀ : 0 < ρ) (hρη : ρ ≤ η) (hρ4 : ρ ≤ 1 / 4)
    (m : ℕ) (hm : (m : ℝ) = ρ * n') :
    ‖((∏ i, (Polynomial.C (1 - (ρ : ℂ)) + Polynomial.C ((ρ : ℂ) * z i) * Polynomial.X)) *
        ∏ j, (Polynomial.C ((1 : ℂ) / 2) * (1 + Polynomial.C (ζ j) * Polynomial.X))).coeff (m + κ / 2)‖ ≤
      (3 * η) ^ ((m : ℤ) - ⌈(κ : ℝ) / 2⌉) *
        Real.exp (4 / 3 * ρ * m + (m : ℝ) ^ 2 / (5 * η ^ 2 * n')) := by
  sorry

end GP2aLowerHalf
