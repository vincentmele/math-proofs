import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_WilliamsVariants

namespace WilliamsVariants

open Classical in
theorem rigid_order_two_count :
    ∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      T ^ c ≤ (((Finset.range (⌊T⌋₊ + 1)).filter (fun w : ℕ =>
        IsRigidOrderTwo w ∧ ∀ p ∈ w.primeFactors, p % 24 = 11)).card : ℝ) := by
  sorry

end WilliamsVariants
