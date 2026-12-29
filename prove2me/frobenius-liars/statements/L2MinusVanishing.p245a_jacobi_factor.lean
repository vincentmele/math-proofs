import Mathlib
import Definitions.Def_L2MinusVanishing
open Polynomial

namespace L2MinusVanishing

theorem p245a_jacobi_factor (a : ℤ) (n : ℕ) (hn : n ≠ 0) :
    jacobiSym a n = ∏ p ∈ n.primeFactors, jacobiSym a p ^ n.factorization p := by
  sorry

end L2MinusVanishing
