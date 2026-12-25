import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_WilliamsVariants
import P2MRelease.Close
import Proofs.Sol_WilliamsVariants_trace_form_order_two


namespace WilliamsVariants

theorem trace_form_order_two (n : ℕ) (hn : 2 ≤ n) :
    (∀ A : Matrix (Fin 2) (Fin 2) ℤ, (((A ^ n).trace : ℤ) : ZMod n) = ((A.trace : ℤ) : ZMod n)) ↔
    (n.Prime ∨ ShuniaWilliams.IsCarmichaelOfOrder 2 n) := by
  p2m_close @P2MRelease.sol_WilliamsVariants_trace_form_order_two

end WilliamsVariants
