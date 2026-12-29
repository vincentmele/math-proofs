import Mathlib
import Definitions.Def_L2MinusVanishing
import Definitions.Def_L2MinusVanishingV2

namespace L2MinusVanishing

open Classical in
theorem sec6_step1_exceptional :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ∃ d : ℕ, (d ∣ n ∨ d ∣ n + 1) ∧ x ^ (1 / 4 : ℝ) < d ∧
          (Pplus d : ℝ) ≤ T1 x)).card : ℝ) ≤ x * Real.exp (-(Lx x ^ 3) / 5) := by
  sorry

end L2MinusVanishing
