import Mathlib
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_p210c_few
open Real Filter
open scoped Topology

namespace HigherCarmichael

theorem p210c_few (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x → ∀ M : ℕ, M ≠ 0 → (M : ℝ) ≤ x ^ 5 →
      (4 : ℝ) ^ M.primeFactors.card ≤ x ^ ε := by
  p2m_close @P2MRelease.sol_HigherCarmichael_p210c_few

end HigherCarmichael
