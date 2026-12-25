import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
import Definitions.Def_CarmichaelShortT11

namespace CarmichaelShort

theorem t11_kf_spec (p : T11.Par) (hε0 : 0 < p.ε0) (hε1 : p.ε0 ≤ 1 / 10) (hA0 : 1 ≤ p.A0)
    (hU0 : 0 ≤ p.U0) (ℓ : ℝ) (hℓ : 1 ≤ ℓ) (hL : 1 ≤ T11.Lam p ℓ) :
    9 / 2 * T11.Kup p ℓ * (0.77 : ℝ) ^ T11.kf p ℓ * ℓ ≤ 1 / 2 := by sorry

end CarmichaelShort
