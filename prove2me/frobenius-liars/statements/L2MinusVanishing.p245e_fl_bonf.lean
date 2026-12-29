import Mathlib
import Definitions.Def_L2MinusVanishing

namespace L2MinusVanishing

theorem p245e_fl_bonf (T : Finset ℕ) (m : ℕ) (y : ℕ → ℝ) (hy : ∀ p ∈ T, 0 ≤ y p ∧ y p ≤ 1) :
    0 ≤ (-1 : ℝ) ^ m * ((∑ S ∈ T.powerset with S.card ≤ m, (-1 : ℝ) ^ S.card * ∏ p ∈ S, y p) -
        ∏ p ∈ T, (1 - y p)) ∧
    (-1 : ℝ) ^ m * ((∑ S ∈ T.powerset with S.card ≤ m, (-1 : ℝ) ^ S.card * ∏ p ∈ S, y p) -
        ∏ p ∈ T, (1 - y p)) ≤ (∑ p ∈ T, y p) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
  sorry

end L2MinusVanishing
