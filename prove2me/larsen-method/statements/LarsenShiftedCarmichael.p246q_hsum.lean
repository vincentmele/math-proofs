import Mathlib

namespace LarsenShiftedCarmichael

theorem p246q_hsum : ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M →
    ∑ m ∈ Finset.Icc 1 M, (∏ p ∈ m.primeFactors.filter (fun p => 2 < p), (1 - 2 / (p : ℝ))⁻¹) / m ≤
      C * (1 + Real.log M) := by
  sorry

end LarsenShiftedCarmichael
