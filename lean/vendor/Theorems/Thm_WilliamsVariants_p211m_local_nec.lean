import Mathlib
import P2MRelease.Close
import Proofs.Sol_WilliamsVariants_p211m_local_nec

namespace WilliamsVariants

theorem p211m_local_nec (p n : ℕ) [Fact p.Prime] (hn : 1 ≤ n)
    (h : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod p), (M ^ n).trace = M.trace) :
    ∃ i : ℕ, n % (p ^ 2 - 1) = p ^ i % (p ^ 2 - 1) := by
  p2m_close @P2MRelease.sol_WilliamsVariants_p211m_local_nec

end WilliamsVariants
