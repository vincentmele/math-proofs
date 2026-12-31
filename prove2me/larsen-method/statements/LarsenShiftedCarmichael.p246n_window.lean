import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246n_window (ι c C A c₀ ε : ℝ) (hι : 0 < ι) (hc : 0 < c) (hC : 1 < C) (hA : 0 < A)
    (hc₀ : 0 < c₀) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      1 < x ∧ 4 / ε ≤ Real.log x ∧ 2 ≤ Real.log x ∧ 1 ≤ Real.log (Real.log x) ∧
      Real.log x / Real.log (Real.log x) ^ 3 < x ^ ι ∧
      4 * (⌊1 / ι⌋₊ : ℝ) * Real.log x ^ (⌊1 / ι⌋₊ + 6) ≤ x ^ ι ∧
      ∀ s : ℕ, 3 ≤ s → (s : ℝ) < Real.log x / Real.log (Real.log x) ^ 3 →
      ∀ X : ℝ, x ^ ι ≤ 2 * X → X ≤ x → ∀ n : ℕ,
        3 * C * (s + 1) * Real.log x ≤ n * Real.log (2 * X) →
        n * Real.log (2 * X) ≤ 3 * C * (s + 1) * Real.log x + Real.log (2 * X) →
        4 * (n : ℝ) ≤ Real.log x ∧ 16 ≤ (2 * X) ^ n ∧
        (4 * Real.log x ^ 5) ^ n * (n : ℝ) ^ (n * ⌊1 / ι⌋₊) *
          (4 * (1 + Real.log ((2 * X) ^ n)) ^ (s - 1) / x ^ c +
            4 * Real.exp (A * (s + 1) * Real.log (s + Real.log ((2 * X) ^ n) + 2 * C * Real.log x)) *
              (Real.exp (-c₀ * Real.sqrt (Real.log ((2 * X) ^ n))) +
                x ^ (2 * C) * ((2 * X) ^ n) ^ (-1 / ((s : ℝ) + 1)) +
                ((2 * X) ^ n) ^ (-1 / (2 * ((s : ℝ) + 1))))) < 1 := by
  sorry

end LarsenShiftedCarmichael
