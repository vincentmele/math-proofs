import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_WilliamsVariants

namespace WilliamsVariants

open Classical in
theorem rigid_consequences :
    (∀ w : ℕ, IsRigidOrderTwo w → (∀ p ∈ w.primeFactors, p % 24 = 11) →
      w % 24 = 1 ∧ Even w.primeFactors.card) ∧
    (∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      T ^ c ≤ (((Finset.range (⌊T⌋₊ + 1)).filter IsSuperCarmichael).card : ℝ)) ∧
    ({w : ℕ | IsRigidOrderTwo w}.Infinite ∧ {N : ℕ | IsSuperCarmichael N}.Infinite) := by
  sorry

end WilliamsVariants
