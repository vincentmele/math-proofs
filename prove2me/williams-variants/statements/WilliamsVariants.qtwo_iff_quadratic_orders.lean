import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_WilliamsVariants

namespace WilliamsVariants

open Polynomial in
theorem qtwo_iff_quadratic_orders (n : ℕ) (hsq : Squarefree n) (h1 : 1 < n) (hnp : ¬ n.Prime) :
    IsQTwo n ↔ ∀ P Q : ℤ, IsCoprime (P ^ 2 - 4 * Q) (n : ℤ) →
      ∀ α : AdjoinRoot (quadPoly n P Q), α ^ (n ^ 2) = α := by
  sorry

end WilliamsVariants
