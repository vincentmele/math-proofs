import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246m_bvap (A : ℕ) (κ : ℝ) (hκ : 0 < κ) :
    ∃ C Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → ∀ Q : ℝ, Q ≤ Y ^ ((1 : ℝ) / 2 - κ) →
      ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, apError Y q ≤ C * Y / Real.log Y ^ A := by
  sorry

end LarsenShiftedCarmichael
