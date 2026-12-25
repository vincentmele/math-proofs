import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_WilliamsVariants
import P2MRelease.Close
import Proofs.Sol_WilliamsVariants_matrix_form_order_two


namespace WilliamsVariants

theorem matrix_form_order_two (n : ℕ) (hn : 2 ≤ n) :
    (∀ A : Matrix (Fin 2) (Fin 2) ℤ,
      ((A ^ n).charpoly).map (Int.castRingHom (ZMod n)) = (A.charpoly).map (Int.castRingHom (ZMod n))) ↔
    (n.Prime ∨ ShuniaWilliams.IsCarmichaelOfOrder 2 n) := by
  p2m_close @P2MRelease.sol_WilliamsVariants_matrix_form_order_two

end WilliamsVariants
