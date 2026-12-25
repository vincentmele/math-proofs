import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_count_beta0
open ABCarmichael

namespace ABCarmichaelOmega

theorem count_beta0 :
    GRHStatement → ∀ a b : ℤ, a ≠ 0 → b ≠ 0 → (Even a ∨ Odd b) →
      (∀ α : ℝ, beta0 < α → α < 1 / 2 → ∀ ε : ℝ, 0 < ε →
        ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
          (R : ℝ) ^ ((1 / α - 1 - ε) * R) ≤ countExact a b ((R : ℝ) ^ ((R : ℝ) / α)) R) ∧
      (∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
        ∃ n : ℕ, IsABCarmichael a b n ∧ Nat.Coprime n (2 * a * b).natAbs ∧ n.primeFactors.card = R) := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_count_beta0

end ABCarmichaelOmega
