import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246u_rint (η : ℝ) (hη : 0 < η) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ R₁ R₂ : ℝ,
      Real.log x / Real.log (Real.log x) ^ 3 ≤ R₁ → R₂ ≤ Real.log x * Real.log (Real.log x) ^ 3 →
      ∑ r ∈ (Finset.Icc 1 ⌊R₂⌋₊).filter (fun r : ℕ => r.Prime ∧ R₁ ≤ (r : ℝ)), (1 : ℝ) / ((r : ℝ) - 1) ≤ η := by
  sorry

end LarsenShiftedCarmichael
