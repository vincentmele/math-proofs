import Mathlib

namespace LarsenShiftedCarmichael

theorem p246m_invphi (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (Nat.totient n : ℝ) ≤ 3 * (1 + Real.log N) ^ 2 := by
  sorry

end LarsenShiftedCarmichael
