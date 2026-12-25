import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_wright_question_4
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem wright_question_4 :
    (GRHStatement → ∀ a : ℤ, a ≠ 0 → ∀ Q : ℕ, Q.Prime → Odd Q → ¬ (Q : ℤ) ∣ a →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, T ^ (1 - beta0 - ε) ≤
        ({n : ℕ | IsABCarmichael a a n ∧ Nat.Coprime n a.natAbs ∧ Q ∣ n ∧
          (n : ℝ) ≤ T}.ncard : ℝ)) ∧
    (∀ a : ℤ, a ≠ 0 → ∀ n : ℕ, IsABCarmichael a a n → Nat.Coprime n a.natAbs → ¬ Even n) := by
  p2m_close @P2MRelease.sol_ABCarmichael_wright_question_4

end ABCarmichael
