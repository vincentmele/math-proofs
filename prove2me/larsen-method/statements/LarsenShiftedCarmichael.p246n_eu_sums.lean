import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246n_eu_sums : ∃ A₂ : ℝ, 0 < A₂ ∧ ∀ s : ℕ, 3 ≤ s → ∀ (N : ℕ) (B : Finset ℕ), B.card ≤ 3 →
    ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
      (if p ∈ B then 2 * (s : ℝ) else if p ≤ 4 * s ^ 2 then 3 * s * (p : ℝ) ^ (-(1 - 1 / ((s : ℝ) + 1)))
        else 5 * (s : ℝ) ^ 2 * ((p : ℝ) ^ (-(1 - 1 / ((s : ℝ) + 1)))) ^ 2) ≤
      A₂ * ((s : ℝ) + 1) * Real.log ((s : ℝ) + 1) := by
  sorry

end LarsenShiftedCarmichael
