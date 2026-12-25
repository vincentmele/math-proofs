import Mathlib
import Definitions.Def_ABCarmichael
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem factor_necessary (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (n : ℕ) (hn : IsABCarmichael a b n)
    (hcop : Nat.Coprime n b.natAbs) (m₀ : ℕ) (hm₀ : 1 ≤ m₀) (hdvd : m₀ ∣ n) :
    Odd m₀ ∧ Nat.Coprime m₀ b.natAbs ∧
      ∀ ℓ ∈ m₀.primeFactors, Int.gcd ((ℓ : ℤ) - a) (b * m₀) = 1 := by
  sorry

end ABCarmichael
