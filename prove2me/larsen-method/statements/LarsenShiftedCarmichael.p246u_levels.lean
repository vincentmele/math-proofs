import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246u_levels (ι δ : ℝ) (hι : 0 < ι) (hι' : ι ≤ 1 / 100) (hδ : 4 * ι < δ) (hδ' : δ ≤ 1 / 5) (M X₀ : ℝ) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ x : ℝ, 1 < x → L₀ ≤ Real.log x → ∀ d p : ℕ, 1 ≤ d → (d : ℝ) ≤ x ^ (δ - 4 * ι) →
      x ^ ι < (p : ℝ) → (p : ℝ) ≤ x ^ (5 * ι / 4) →
      ((2 * p * d : ℕ) : ℝ) ≤ (x / (2 * p)) ^ (δ - 2 * ι - 7 * ι ^ 2) ∧
      (x / (2 * p)) ^ ((δ - 2 * ι - 7 * ι ^ 2) + 2 * (1 + ι) * (ι * (1 + 2 * ι))) ≤ x ^ δ ∧
      x ^ ι < (x / (2 * p)) ^ (ι * (1 + 2 * ι)) ∧ M ≤ Real.log (x / (2 * p)) ∧ X₀ ≤ x / (2 * p) ∧
      Real.log (x / (2 * p)) ≤ Real.log x ∧ 0 < Real.log (x / (2 * p)) := by
  sorry

end LarsenShiftedCarmichael
