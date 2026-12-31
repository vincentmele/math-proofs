import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelLC
import Theorems.Thm_LarsenShiftedCarmichael_thm_lc_from_route
import Theorems.Thm_LarsenShiftedCarmichael_lemma_lc_square_multiplier

open LarsenShiftedCarmichael in
theorem solution (m : ℕ) (hm : 0 < m) (r : ℤ) (hr : IsLCCompatible r m) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x ^ ((1 : ℝ) / 108 - ε) < (lcCountAP r m x : ℝ) :=
  thm_lc_from_route lemma_lc_square_multiplier m hm r hr ε hε
