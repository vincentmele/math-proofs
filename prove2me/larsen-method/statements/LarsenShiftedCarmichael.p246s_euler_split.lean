import Mathlib

namespace LarsenShiftedCarmichael

theorem p246s_euler_split (v : ℤ) (hv : Squarefree v) (hv1 : v ≠ 1) (W : ℕ) (hW : 0 < W) (hWv : 8 * v ∣ (W : ℤ)) :
    ∃ E : ℝ, ∀ T : ℕ, 3 ≤ T →
      ∑ s ∈ (Finset.Icc 1 T).filter (fun s => ∀ q ∈ s.primeFactors, ¬ q ∣ W ∧ jacobiSym v q = 1),
        (∏ p ∈ s.primeFactors.filter (fun p => 2 < p), (1 - 2 / (p : ℝ))⁻¹) / s ≤
        E * Real.sqrt (Real.log T) := by
  sorry

end LarsenShiftedCarmichael
