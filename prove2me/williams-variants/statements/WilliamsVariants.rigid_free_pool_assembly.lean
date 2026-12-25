import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_WilliamsVariants

namespace WilliamsVariants

theorem rigid_free_pool_assembly :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      ∃ pool : Finset ℕ, pool.card = ⌊X ^ 6⌋₊ ∧
        ∀ H ⊆ pool, H.card = ⌊X ^ 3⌋₊ →
          ∃ w : ℕ, IsRigidOrderTwo w ∧ (∀ p ∈ w.primeFactors, p % 24 = 11) ∧
            Real.log w ≤ C * X ^ 3 * Real.log X ∧
            w.primeFactors ∩ pool ⊆ H ∧
            (H.card : ℝ) < ((w.primeFactors ∩ pool).card : ℝ) + X ^ (0.6 : ℝ) := by
  sorry

end WilliamsVariants
