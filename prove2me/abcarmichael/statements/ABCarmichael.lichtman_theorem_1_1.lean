import Mathlib
import Definitions.Def_ABCarmichael
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem lichtman_theorem_1_1 (a : ℤ) (ha : 0 < a) (β : ℝ) (hβ : lichtmanExp < β) :
    ∃ C c₀ x₀ : ℝ, 1 ≤ C ∧ 0 < c₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      c₀ * x / (Real.log x) ^ C ≤
        ({p : ℕ | p.Prime ∧ x < p ∧ (p : ℝ) ≤ 2 * x ∧
          ∀ q ∈ ((p : ℤ) - a).natAbs.primeFactors, (q : ℝ) ≤ x ^ β}.ncard : ℝ) := by
  sorry

end ABCarmichael
