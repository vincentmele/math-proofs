import Mathlib
import Definitions.Def_L2MinusVanishing

namespace L2MinusVanishing

theorem fs_prop_8 (n : ℕ) (hn : IsOddComposite n) (a b : ℤ)
    (hJ : jacobiSym (quadPoly a b).discr n = -1) :
    WilliamsClasses.FrobeniusPseudoprime (quadPoly a b) n ↔
      ∀ p ∈ n.primeFactors, LocalMinusTest n p (n.factorization p) a b := by
  sorry

end L2MinusVanishing
