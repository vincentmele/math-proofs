import Mathlib
import Definitions.Def_L2MinusVanishing

namespace L2MinusVanishing

theorem prop_3_1_density :
    (∀ x : ℝ, 3 ≤ x →
      (Zcount x : ℤ) = (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => n % 12 = 9)).card : ℤ) +
        (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => n % 12 = 1)).card : ℤ) - 1 - (piAP x 12 1 : ℤ) -
          (V1count x : ℤ)) ∧
    (∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
      |(Zcount x : ℝ) - (x / 6 - (piAP x 12 1 : ℝ) - (V1count x : ℝ))| ≤ C) ∧
    (∃ C : ℝ, ∀ x : ℝ, 3 ≤ x →
      |(Vstar x : ℝ) - (x / 3 - (Nat.primeCounting ⌊x⌋₊ : ℝ) + (piAP x 12 1 : ℝ) + (V1count x : ℝ))| ≤ C) := by
  sorry

end L2MinusVanishing
