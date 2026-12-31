import Mathlib

namespace LarsenShiftedCarmichael

theorem p246s_split_recip (v : ℤ) (hv : Squarefree v) (hv1 : v ≠ 1) (W : ℕ) (hW : 0 < W) (hWv : 8 * v ∣ (W : ℤ)) :
    ∃ E : ℝ, ∀ T : ℕ, 3 ≤ T →
      ∑ p ∈ (Finset.range (T + 1)).filter (fun p => p.Prime ∧ ¬ p ∣ W ∧ jacobiSym v p = 1), (1 : ℝ) / p ≤
        Real.log (Real.log T) / 2 + E := by
  sorry

end LarsenShiftedCarmichael
