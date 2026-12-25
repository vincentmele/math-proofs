import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_WilliamsVariants

namespace WilliamsVariants

open Polynomial in
theorem frobenius_of_inert (n : ℕ) (hn : IsSNumber n) (P Q : ℤ)
    (h : ∀ p ∈ n.primeFactors, jacobiSym (P ^ 2 - 4 * Q) p = -1) :
    quadPoly n P Q ∣ X ^ n - (C (P : ZMod n) - X) ∧
    jacobiSym (P ^ 2 - 4 * Q) n = -1 ∧
    Int.gcd (n : ℤ) (2 * Q * (P ^ 2 - 4 * Q)) = 1 := by
  sorry

end WilliamsVariants
