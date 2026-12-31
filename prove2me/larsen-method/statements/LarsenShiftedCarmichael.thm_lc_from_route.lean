import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelLC

namespace LarsenShiftedCarmichael

theorem thm_lc_from_route (h53 : LCSquareMultiplierProperty) (m : ℕ) (hm : 0 < m) (r : ℤ)
    (hr : IsLCCompatible r m) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x ^ ((1 : ℝ) / 108 - ε) < (lcCountAP r m x : ℝ) := by
  sorry

end LarsenShiftedCarmichael
