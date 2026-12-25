import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_classification
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem classification :
    (∀ a b : ℤ, a ≠ 0 → b ≠ 0 → Odd a → Even b →
      ∀ n : ℕ, IsABCarmichael a b n → ¬ Nat.Coprime n b.natAbs) ∧
    (GRHStatement → ∀ a b : ℤ, a ≠ 0 → b ≠ 0 → (Even a ∨ Odd b) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
        T ^ (1 - beta0 - ε) ≤ countCoprime a b T ∧
        T ^ (1 - beta0 - ε) ≤ countPrimeTo a b (2 * a * b) T) := by
  p2m_close @P2MRelease.sol_ABCarmichael_classification

end ABCarmichael
