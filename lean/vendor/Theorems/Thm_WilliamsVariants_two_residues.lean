import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_WilliamsVariants
import P2MRelease.Close
import Proofs.Sol_WilliamsVariants_two_residues


namespace WilliamsVariants

theorem two_residues (n p : ℕ) (hn : 0 < n) (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ∣ n)
    (h1 : (p - 1) ∣ (n - 1)) (h2 : (p + 1) ∣ (n + 1)) :
    ((p ^ 2 - 1) / 2 ∣ (n - p)) ∧
    ((p ^ 2 - 1) ∣ (n - p) ↔ n % (p ^ 2 - 1) = p) ∧
    (¬ (p ^ 2 - 1) ∣ (n - p) ↔ n % (p ^ 2 - 1) = p + (p ^ 2 - 1) / 2) := by
  p2m_close @P2MRelease.sol_WilliamsVariants_two_residues

end WilliamsVariants
