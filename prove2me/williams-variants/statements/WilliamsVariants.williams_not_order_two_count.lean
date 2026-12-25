import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_WilliamsVariants

namespace WilliamsVariants

open Classical in
theorem williams_not_order_two_count :
    ∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      T ^ c ≤ (((Finset.range (⌊T⌋₊ + 1)).filter (fun n : ℕ =>
        ShuniaWilliams.IsWilliamsNumber n ∧ ¬ ShuniaWilliams.IsCarmichaelOfOrder 2 n)).card : ℝ) := by
  sorry

end WilliamsVariants
