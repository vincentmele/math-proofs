import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf

namespace GP2aLowerHalf

theorem upper_bound_three_classes :
    ∃ c : ℝ → ℝ, (∀ σ ∈ Set.Ioo (0 : ℝ) 1, 0 < c σ) ∧
      (∀ K : Set ℝ, K ⊆ Set.Ioo 0 1 → IsCompact K → BddAbove (c '' K)) ∧
      ∀ σ ∈ Set.Ioo (0 : ℝ) 1, ∀ x : ℝ, 3 ≤ x → ∀ k : ℕ, 1 ≤ k → ∀ s t : ℝ, 0 < s → 0 < t → t + s ≤ 1 →
        2 ≤ x ^ s →
        carmichaelCount k x ≤ x ^ t + 2 * x ^ (1 - s) + x ^ (t + s) +
          ((k : ℝ) + 1) * (1 + Real.log x) * x ^ (1 - t + σ * (t + s)) *
            Real.exp (c σ * k * Real.log x ^ (1 - σ)) := by
  sorry

end GP2aLowerHalf
