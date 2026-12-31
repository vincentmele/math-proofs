import Mathlib

namespace LarsenShiftedCarmichael

open NumberField NumberField.InfinitePlace in
theorem p246i_kbound (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : Module.finrank ℚ K = n)
    (hn2 : 2 ≤ n) (Kc : ℝ → ℂ)
    (hKc : ∀ w : ℝ, Kc w = ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ,
      (w : ℂ) ^ (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I + (n : ℂ)) *
        ((|(discr K : ℝ)| : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
        ((Complex.Gammaℝ (1 - (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ nrRealPlaces K *
            Complex.Gammaℂ (1 - (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ nrComplexPlaces K) /
          ((Complex.Gammaℝ (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ nrRealPlaces K *
              Complex.Gammaℂ (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ nrComplexPlaces K) *
            ∏ j ∈ Finset.range (n + 1), (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I + (j : ℂ))))) :
    (∀ w : ℝ, 0 < w → |(Kc w).re| ≤ ((n : ℝ) + 1) ^ (16 * ((n : ℝ) + 1)) *
        |(discr K : ℝ)| ^ (1 + 1 / (2 * (n : ℝ))) * w ^ ((n : ℝ) - 1 / 2 - 1 / (2 * (n : ℝ)))) ∧
    (∀ w z : ℝ, 0 < z → z ≤ w →
      |∑ l ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - l) * (n.choose l : ℝ) * (Kc (w + (l : ℝ) * z)).re| ≤
        ((n : ℝ) + 1) ^ (16 * ((n : ℝ) + 1)) * z ^ n * |(discr K : ℝ)| ^ (1 / (2 * (n : ℝ))) *
          w ^ (1 / 2 - 1 / (2 * (n : ℝ)))) := by
  sorry

end LarsenShiftedCarmichael
