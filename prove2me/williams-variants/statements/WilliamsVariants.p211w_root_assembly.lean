import Mathlib
import Definitions.Def_ShuniaWilliams

namespace WilliamsVariants

theorem p211w_root_assembly :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      ∃ pool : Finset ℕ, pool.card = ⌊X ^ 6⌋₊ ∧
        ∀ H ⊆ pool, H.card = ⌊X ^ 3⌋₊ →
          ∃ n : ℕ,
            (ShuniaWilliams.IsWilliamsNumber n ∧ n % 24 = 23 ∧ Odd n.primeFactors.card ∧
              ∃ p₀ ∈ n.primeFactors, p₀ % 24 = 23 ∧ (p₀ ^ 2 - 1) ∣ (n - p₀) ∧
                ∀ p ∈ n.primeFactors, p ≠ p₀ → p % 24 = 11 ∧ ¬ (p ^ 2 - 1) ∣ (n - p)) ∧
            Real.log n ≤ C * X ^ 3 * Real.log X ∧
            n.primeFactors ∩ pool ⊆ H ∧
            (H.card : ℝ) < ((n.primeFactors ∩ pool).card : ℝ) + X ^ (0.6 : ℝ) := by
  sorry

end WilliamsVariants
