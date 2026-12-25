import Mathlib
import Definitions.Def_ShuniaWilliams

namespace WilliamsVariants

theorem p211m_trace_nec (n : ℕ) (hn : 2 ≤ n)
    (h : ∀ A : Matrix (Fin 2) (Fin 2) ℤ,
      (((A ^ n).trace : ℤ) : ZMod n) = ((A.trace : ℤ) : ZMod n)) :
    n.Prime ∨ ShuniaWilliams.IsCarmichaelOfOrder 2 n := by
  sorry

end WilliamsVariants
