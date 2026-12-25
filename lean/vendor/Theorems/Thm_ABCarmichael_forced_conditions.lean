import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_forced_conditions
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem forced_conditions (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (n : ℕ) (hn : IsABCarmichael a b n) :
    (∀ p ∈ n.primeFactors, ∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ (p : ℤ) - a → (ℓ : ℤ) ∣ b → ℓ ∣ n) ∧
    (∀ p ∈ n.primeFactors, Nat.Coprime n b.natAbs → Int.gcd ((p : ℤ) - a) b = 1) ∧
    (∀ p ∈ n.primeFactors, ∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ (p : ℤ) - a → ℓ ∣ n → (ℓ : ℤ) ∣ b) ∧
    (Odd a → (2 : ℤ) ∣ (n : ℤ) - b) ∧
    (Even a → Odd b → Odd n) ∧
    (Nat.Coprime n b.natAbs → (Even a ∨ Odd b) ∧ Odd n) := by
  p2m_close @P2MRelease.sol_ABCarmichael_forced_conditions

end ABCarmichael
