import Mathlib

namespace LarsenShiftedCarmichael

theorem p246i_growth (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : Module.finrank ℚ K = n)
    (R : ℂ → ℂ) (hR : Differentiable ℂ R)
    (hRz : ∀ s : ℂ, 1 < s.re → R s = (s - 1) * NumberField.dedekindZeta K s) :
    ∃ C : ℝ, ∀ s : ℂ, (-1 / 4 : ℝ) ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| →
      ‖R s‖ ≤ C * |s.im| ^ ((n : ℝ) + 3 / 4) := by
  sorry

end LarsenShiftedCarmichael
