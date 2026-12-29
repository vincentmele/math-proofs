import Mathlib
import Definitions.Def_L2MinusVanishing

namespace L2MinusVanishing

theorem p245e_li_facts : ∃ t₂ : ℝ, 2 ≤ t₂ ∧ ∀ t : ℝ, t₂ ≤ t →
    1 ≤ Real.log (li t / 2) ∧ li t / 2 ≤ t ∧ Real.log t / 2 ≤ Real.log (li t / 2) ∧
      t ≤ 8 * (li t / 2 * Real.log (li t / 2)) ∧ t ≤ 4 * (li t / 2) * Real.log t := by
  sorry

end L2MinusVanishing
