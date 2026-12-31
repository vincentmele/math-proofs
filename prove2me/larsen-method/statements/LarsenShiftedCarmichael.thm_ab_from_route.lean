import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelAB

namespace LarsenShiftedCarmichael

theorem thm_ab_from_route (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : Odd b) (hmult : ABSquareMultiplierProperty a b)
    (m : ℕ) (hm : 0 < m) (r : ℤ) (hr : IsABCompatible a b r m) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x ^ ((1 : ℝ) / 108 - ε) < (abCountAP a b r m x : ℝ) := by
  sorry

end LarsenShiftedCarmichael
