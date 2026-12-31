import Mathlib

namespace LarsenShiftedCarmichael

theorem p246s_chi_count (v : ℤ) (hv : Squarefree v) (hv1 : v ≠ 1) (W : ℕ) (hW : 0 < W) (hWv : 8 * v ∣ (W : ℤ)) :
    ∃ C : ℝ, ∀ t : ℝ, 2 ≤ t →
      |∑ k ∈ Finset.Icc 0 ⌊t⌋₊, (if k.Prime ∧ Nat.Coprime k W then (jacobiSym v k : ℝ) else 0)| ≤
        C * t / Real.log t ^ 2 := by
  sorry

end LarsenShiftedCarmichael
