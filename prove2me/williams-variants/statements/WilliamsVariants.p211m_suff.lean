import Mathlib
import Definitions.Def_ShuniaWilliams

namespace WilliamsVariants

theorem p211m_suff (n : ℕ) (hn : 2 ≤ n) (h : n.Prime ∨ ShuniaWilliams.IsCarmichaelOfOrder 2 n) :
    ∀ A : Matrix (Fin 2) (Fin 2) ℤ,
      ((A ^ n).charpoly).map (Int.castRingHom (ZMod n)) =
        (A.charpoly).map (Int.castRingHom (ZMod n)) := by
  sorry

end WilliamsVariants
