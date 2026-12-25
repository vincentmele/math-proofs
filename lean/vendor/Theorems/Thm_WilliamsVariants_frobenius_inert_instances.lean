import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_WilliamsVariants
import P2MRelease.Close
import Proofs.Sol_WilliamsVariants_frobenius_inert_instances


namespace WilliamsVariants

theorem frobenius_inert_instances :
    (∀ p : ℕ, p.Prime → p % 48 = 35 →
      jacobiSym (-4) p = -1 ∧ jacobiSym 8 p = -1 ∧ jacobiSym (-3) p = -1 ∧ jacobiSym 24 p = -1) ∧
    (∀ r : ℕ, r.Prime → r % 8 = 5 → ∀ t : ℕ, r ∣ t ^ 2 + 1 →
      ∀ p : ℕ, p.Prime → p % 48 = 35 → p % r = t % r → jacobiSym (r : ℤ) p = -1) := by
  p2m_close @P2MRelease.sol_WilliamsVariants_frobenius_inert_instances

end WilliamsVariants
