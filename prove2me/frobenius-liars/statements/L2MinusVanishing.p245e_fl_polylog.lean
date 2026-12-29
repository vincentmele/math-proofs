import Mathlib
import Definitions.Def_L2MinusVanishing

namespace L2MinusVanishing

theorem p245e_fl_polylog (m : ℕ) : ∃ M : ℝ, 0 < M ∧ ∀ y : ℝ, 2 ≤ y → ∀ D : Finset ℕ,
    (∀ d ∈ D, Squarefree d ∧ (d : ℝ) ≤ y) →
      ∑ d ∈ D, (m : ℝ) ^ d.primeFactors.card / d ≤ M * Real.log y ^ m := by
  sorry

end L2MinusVanishing
