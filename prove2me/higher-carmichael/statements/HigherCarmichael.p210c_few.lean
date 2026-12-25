import Mathlib
open Real Filter
open scoped Topology

namespace HigherCarmichael

theorem p210c_few (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x → ∀ M : ℕ, M ≠ 0 → (M : ℝ) ≤ x ^ 5 →
      (4 : ℝ) ^ M.primeFactors.card ≤ x ^ ε := by
  sorry

end HigherCarmichael
