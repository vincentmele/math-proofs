import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import Theorems.Thm_LarsenShiftedCarmichael_thm_1_7
import Theorems.Thm_LarsenShiftedCarmichael_thm_1_8_from_route
import Theorems.Thm_LarsenShiftedCarmichael_lemma_9_6_square_multiplier

open LarsenShiftedCarmichael

theorem solution (m : ℕ) (hm : 0 < m) (r : ℤ) (hr : IsCompatible r m) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x ^ ((1 : ℝ) / 108 - ε) < (carmichaelCountAP r m x : ℝ) :=
  thm_1_8_from_route
    (fun m₀ hm₀ hodd hsq ℓ₀ hℓ₀ q₀ hq₀ a₀ hcop h2 ε hε =>
      LarsenShiftedCarmichael.thm_1_7 m₀ hm₀ hodd hsq ℓ₀ hℓ₀ q₀ hq₀ a₀ hcop h2 ε hε)
    (fun q hq a ha h12 g hg hgodd hgsq =>
      lemma_9_6_square_multiplier q hq a ha h12 g hg hgodd hgsq)
    m hm r hr ε hε
