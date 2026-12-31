import Mathlib

namespace LarsenShiftedCarmichael

theorem p246m_pnt (A : ℕ) :
    ∃ C W₀ : ℝ, ∀ w : ℝ, W₀ ≤ w →
      |(Nat.primeCounting ⌊w⌋₊ : ℝ) - ∫ t in (2 : ℝ)..w, 1 / Real.log t| ≤
        C * w / Real.log w ^ A := by
  sorry

end LarsenShiftedCarmichael
