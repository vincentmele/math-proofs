import Mathlib
import Definitions.Def_ShuniaWilliams
import P2MRelease.Close
import Proofs.Sol_WilliamsVariants_p211m_suff

namespace WilliamsVariants

theorem p211m_suff (n : ℕ) (hn : 2 ≤ n) (h : n.Prime ∨ ShuniaWilliams.IsCarmichaelOfOrder 2 n) :
    ∀ A : Matrix (Fin 2) (Fin 2) ℤ,
      ((A ^ n).charpoly).map (Int.castRingHom (ZMod n)) =
        (A.charpoly).map (Int.castRingHom (ZMod n)) := by
  p2m_close @P2MRelease.sol_WilliamsVariants_p211m_suff

end WilliamsVariants
