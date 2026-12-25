import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_WilliamsVariants

namespace WilliamsVariants

theorem trace_form_order_two (n : ℕ) (hn : 2 ≤ n) :
    (∀ A : Matrix (Fin 2) (Fin 2) ℤ, (((A ^ n).trace : ℤ) : ZMod n) = ((A.trace : ℤ) : ZMod n)) ↔
    (n.Prime ∨ ShuniaWilliams.IsCarmichaelOfOrder 2 n) := by
  sorry

end WilliamsVariants
