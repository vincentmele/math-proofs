import Mathlib

namespace LarsenShiftedCarmichael

open NumberField.InfinitePlace in
theorem p246i_gdecay (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : Module.finrank ℚ K = n)
    (hn2 : 2 ≤ n) :
    ∃ C : ℝ, ∀ s : ℂ, (-1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) ≤ s.re → s.re ≤ -1 / 4 → 1 ≤ |s.im| →
      ‖(Complex.Gammaℝ (1 - s) ^ nrRealPlaces K * Complex.Gammaℂ (1 - s) ^ nrComplexPlaces K) /
          ((Complex.Gammaℝ s ^ nrRealPlaces K * Complex.Gammaℂ s ^ nrComplexPlaces K) *
            ∏ j ∈ Finset.range (n + 1), (s + (j : ℂ)))‖ ≤ C * |s.im| ^ (-(1 / 2 : ℝ)) := by
  sorry

end LarsenShiftedCarmichael
