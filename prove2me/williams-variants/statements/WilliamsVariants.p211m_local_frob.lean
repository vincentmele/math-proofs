import Mathlib

namespace WilliamsVariants

theorem p211m_local_frob (p n : ℕ) [Fact p.Prime] (hn : 1 ≤ n)
    (h : ∃ i : ℕ, n % (p ^ 2 - 1) = p ^ i % (p ^ 2 - 1))
    (M : Matrix (Fin 2) (Fin 2) (ZMod p)) : (M ^ n).charpoly = M.charpoly := by
  sorry

end WilliamsVariants
