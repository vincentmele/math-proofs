import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_count_of_supply
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem count_of_supply (hGRH : GRHStatement) (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (∀ α : ℝ, 0 < α → α < 1 / 2 → Supply 1 a b.natAbs α →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, T ^ (1 - α - ε) ≤ countCoprime a b T) ∧
    ((∀ α : ℝ, 0 < α → α < 1 → Supply 1 a b.natAbs α) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, T ^ (1 - ε) ≤ countCoprime a b T) := by
  p2m_close @P2MRelease.sol_ABCarmichael_count_of_supply

end ABCarmichael
