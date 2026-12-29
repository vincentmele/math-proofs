import Mathlib
import Definitions.Def_L2MinusVanishing

namespace L2MinusVanishing

open Classical in
theorem p245k_smooth_sum (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (N : ℕ) :
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => ∀ p ∈ n.primeFactors, p ∈ T), (1 : ℝ) / n ≤
      ∏ p ∈ T, (1 - 1 / (p : ℝ))⁻¹ := by
  sorry

end L2MinusVanishing
