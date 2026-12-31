import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelAB

namespace LarsenShiftedCarmichael

theorem cor_ab_reduced (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : Odd b) :
    (∀ (m : ℕ), 0 < m → ∀ (r : ℤ), Int.gcd r m = 1 →
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x ^ ((1 : ℝ) / 108 - ε) < (abCountAP a b r m x : ℝ)) ↔
    ((a = 1 ∧ (b ≡ 1 [ZMOD 12] ∨ b ≡ 11 [ZMOD 12])) ∨ (a = -1 ∧ b ≡ 11 [ZMOD 12])) := by
  sorry

end LarsenShiftedCarmichael
