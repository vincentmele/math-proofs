import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_prescribed_factor
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem prescribed_factor (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (hab : Even a ∨ Odd b)
    (m₀ : ℕ) (hm₀ : 1 ≤ m₀) (hsq : Squarefree m₀) :
    ((∃ n : ℕ, IsABCarmichael a b n ∧ Nat.Coprime n b.natAbs ∧ m₀ ∣ n) →
      (Odd m₀ ∧ Nat.Coprime m₀ b.natAbs ∧
        ∀ ℓ ∈ m₀.primeFactors, Int.gcd ((ℓ : ℤ) - a) (b * m₀) = 1)) ∧
    ((∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, T ^ (1 - beta0 - ε) ≤
        ({n : ℕ | IsABCarmichael a b n ∧ Nat.Coprime n b.natAbs ∧ m₀ ∣ n ∧ (n : ℝ) ≤ T}.ncard : ℝ)) →
      (∃ n : ℕ, IsABCarmichael a b n ∧ Nat.Coprime n b.natAbs ∧ m₀ ∣ n)) ∧
    (GRHStatement →
      (Odd m₀ ∧ Nat.Coprime m₀ b.natAbs ∧
        ∀ ℓ ∈ m₀.primeFactors, Int.gcd ((ℓ : ℤ) - a) (b * m₀) = 1) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, T ^ (1 - beta0 - ε) ≤
        ({n : ℕ | IsABCarmichael a b n ∧ Nat.Coprime n b.natAbs ∧ m₀ ∣ n ∧ (n : ℝ) ≤ T}.ncard : ℝ)) := by
  p2m_close @P2MRelease.sol_ABCarmichael_prescribed_factor

end ABCarmichael
