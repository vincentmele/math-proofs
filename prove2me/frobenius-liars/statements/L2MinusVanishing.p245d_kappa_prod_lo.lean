import Mathlib
import Definitions.Def_L2MinusVanishing

namespace L2MinusVanishing

theorem p245d_kappa_prod_lo :
    (6351 / 10000 : ℝ) < ∏ ℓ ∈ Finset.range 8192, (if ℓ.Prime ∧ 5 ≤ ℓ then (ℓ : ℝ) ^ 2 * ((ℓ : ℝ) - 3) / ((ℓ : ℝ) - 1) ^ 3 else 1) := by
  sorry

end L2MinusVanishing
