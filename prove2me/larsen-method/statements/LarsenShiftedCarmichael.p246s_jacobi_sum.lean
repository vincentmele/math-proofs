import Mathlib

namespace LarsenShiftedCarmichael

theorem p246s_jacobi_sum (v : ℤ) (hv : Squarefree v) (hv1 : v ≠ 1) (W : ℕ) (hW : 0 < W) (hWv : 8 * v ∣ (W : ℤ)) :
    ∑ a ∈ (Finset.range W).filter (fun a => Nat.Coprime a W), jacobiSym v a = 0 := by
  sorry

end LarsenShiftedCarmichael
