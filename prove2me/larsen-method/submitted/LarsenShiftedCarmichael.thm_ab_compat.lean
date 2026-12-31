import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelAB
import Theorems.Thm_LarsenShiftedCarmichael_thm_ab_from_route
import Theorems.Thm_LarsenShiftedCarmichael_ab_square_multiplier

open LarsenShiftedCarmichael in
theorem solution (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : Odd b) (m : ℕ) (hm : 0 < m) (r : ℤ)
    (hr : IsABCompatible a b r m) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x ^ ((1 : ℝ) / 108 - ε) < (abCountAP a b r m x : ℝ) :=
  thm_ab_from_route a b ha hb (ab_square_multiplier a b ha hb) m hm r hr ε hε
