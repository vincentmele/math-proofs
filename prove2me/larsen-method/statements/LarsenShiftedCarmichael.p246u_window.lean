import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246u_window (ι : ℝ) (hι : 0 < ι) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      1 / 6 ≤ ∑ p ∈ (Finset.Icc 1 ⌊x ^ (5 * ι / 4)⌋₊).filter (fun p : ℕ => p.Prime ∧ x ^ ι < (p : ℝ)), (1 : ℝ) / p := by
  sorry

end LarsenShiftedCarmichael
