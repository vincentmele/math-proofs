import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_WilliamsVariants

namespace WilliamsVariants

open Classical in
theorem williams_root_class_23_count :
    ∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      T ^ c ≤ (((Finset.range (⌊T⌋₊ + 1)).filter (fun n : ℕ =>
        ShuniaWilliams.IsWilliamsNumber n ∧ n % 24 = 23 ∧ Odd n.primeFactors.card ∧
        ∃ p₀ ∈ n.primeFactors, p₀ % 24 = 23 ∧ (p₀ ^ 2 - 1) ∣ (n - p₀) ∧
          ∀ p ∈ n.primeFactors, p ≠ p₀ → p % 24 = 11 ∧ ¬ (p ^ 2 - 1) ∣ (n - p))).card : ℝ) := by
  sorry

end WilliamsVariants
