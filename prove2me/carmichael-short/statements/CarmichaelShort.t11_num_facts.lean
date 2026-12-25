import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
import Definitions.Def_CarmichaelShortT11

namespace CarmichaelShort

theorem t11_num_facts (p : T11.Par) (hε0 : 0 < p.ε0) (hε1 : p.ε0 ≤ 1 / 10) (hA0 : 1 ≤ p.A0)
    (hC1 : 1 ≤ p.C1) (hU0 : 0 ≤ p.U0) : ∀ᶠ ℓ : ℝ in Filter.atTop, T11.NF p ℓ := by sorry

end CarmichaelShort
