import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_prescribed_factor
open ABCarmichael

namespace ABCarmichaelOmega

theorem prescribed_factor :
    GRHStatement → ∀ a b : ℤ, a ≠ 0 → b ≠ 0 → (Even a ∨ Odd b) →
    ∀ m₀ : ℕ, 1 ≤ m₀ → Squarefree m₀ → Odd m₀ → Nat.Coprime m₀ b.natAbs →
      (∀ ℓ ∈ m₀.primeFactors, Int.gcd ((ℓ : ℤ) - a) (b * m₀) = 1) →
    ∀ α : ℝ, beta0 < α → α < 1 / 2 → ∀ ε : ℝ, 0 < ε →
      ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
        (R : ℝ) ^ ((1 / α - 1 - ε) * R) ≤
          ({n : ℕ | IsABCarmichael a b n ∧ Nat.Coprime n b.natAbs ∧ m₀ ∣ n ∧
            n.primeFactors.card = m₀.primeFactors.card + R ∧
            (n : ℝ) ≤ (m₀ : ℝ) * (R : ℝ) ^ ((R : ℝ) / α)}.ncard : ℝ) := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_prescribed_factor

end ABCarmichaelOmega
