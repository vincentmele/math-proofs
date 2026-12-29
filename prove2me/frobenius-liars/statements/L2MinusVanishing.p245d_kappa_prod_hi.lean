import Mathlib
import Definitions.Def_L2MinusVanishing

namespace L2MinusVanishing

theorem p245d_kappa_prod_hi :
    ∏ ℓ ∈ Finset.range 1024, (if ℓ.Prime ∧ 5 ≤ ℓ then (ℓ : ℝ) ^ 2 * ((ℓ : ℝ) - 3) / ((ℓ : ℝ) - 1) ^ 3 else 1) < 636 / 1000 := by
  sorry

end L2MinusVanishing
