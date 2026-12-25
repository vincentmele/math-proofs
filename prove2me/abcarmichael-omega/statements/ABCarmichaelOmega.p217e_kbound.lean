import Mathlib

namespace ABCarmichaelOmega

theorem p217e_kbound (T K : ℝ) (hT : 135 ≤ T) (hK0 : 0 ≤ K) (hKT : K ≤ T) (k : ℕ)
    (hk : 8 * Real.log (300 * T) + 1 ≤ k) :
    60 * ((k : ℝ) + 1) * K * (0.71 : ℝ) ^ k ≤ 1 := by
  sorry

end ABCarmichaelOmega
