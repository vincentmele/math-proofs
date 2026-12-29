import Mathlib
import Definitions.Def_L2MinusVanishing

namespace L2MinusVanishing

open Classical in
theorem p245f_sum_lower (c : ℝ) (hc : c < kappa0 / 2) : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    c * lam x ≤ ∑ p ∈ (Finset.Icc 1 ⌊Tpar x⌋₊).filter (fun p : ℕ => p ∈ Qset x), 1 / (p : ℝ) := by
  sorry

end L2MinusVanishing
