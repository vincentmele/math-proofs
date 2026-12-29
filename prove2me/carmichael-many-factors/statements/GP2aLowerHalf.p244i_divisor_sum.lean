import Mathlib

namespace GP2aLowerHalf

theorem p244i_divisor_sum : ∃ c : ℝ → ℝ, (∀ σ ∈ Set.Ioo (0 : ℝ) 1, 0 < c σ) ∧
    (∀ K : Set ℝ, K ⊆ Set.Ioo 0 1 → IsCompact K → BddAbove (c '' K)) ∧
    ∀ σ ∈ Set.Ioo (0 : ℝ) 1, ∀ L : ℕ, 1 ≤ L →
      ∑ d ∈ L.divisors, (d : ℝ) ^ (-σ) ≤ Real.exp (c σ * Real.log L ^ (1 - σ)) := by
  sorry

end GP2aLowerHalf
