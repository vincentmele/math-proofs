import Mathlib

namespace LarsenShiftedCarmichael

theorem p246o_zeta_inv :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧
      ∀ s : ℂ, s ≠ 1 → 1 - c / Real.log (|s.im| + 2) ≤ s.re →
        riemannZeta s ≠ 0 ∧ ‖(riemannZeta s)⁻¹‖ ≤ K * (|s.im| + 2) ^ (3 / 2 : ℝ) := by
  sorry

end LarsenShiftedCarmichael
