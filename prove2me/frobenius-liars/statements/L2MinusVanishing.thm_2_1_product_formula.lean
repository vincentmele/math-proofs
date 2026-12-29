import Mathlib
import Definitions.Def_L2MinusVanishing

namespace L2MinusVanishing

theorem thm_2_1_product_formula (n : ℕ) (hn : IsOddComposite n) :
    (L2minus n : ℚ) =
      (1 / 2) * ∏ p ∈ n.primeFactors, ((uP n p + vP n p : ℤ) : ℚ) -
        (1 / 2) * (∏ p ∈ Epart n, ((uP n p + vP n p : ℤ) : ℚ)) *
          ∏ p ∈ Opart n, ((uP n p - vP n p : ℤ) : ℚ) := by
  sorry

end L2MinusVanishing
