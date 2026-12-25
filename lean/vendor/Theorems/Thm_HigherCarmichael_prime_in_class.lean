import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_prime_in_class
open Real Filter
open scoped Topology

namespace HigherCarmichael

theorem prime_in_class (hGRH : ABCarmichael.GRHStatement) :
    ∃ Z₀ : ℝ, ∀ L : ℕ, 2 ≤ L → ∀ g : ℕ, Nat.Coprime g L → ∀ Z : ℝ, Z₀ ≤ Z →
      ∃ p₀ : ℕ, p₀.Prime ∧ p₀ ≡ g [MOD L] ∧
        ((L : ℝ) * Z) ^ 6 / 2 < (p₀ : ℝ) ∧ (p₀ : ℝ) < ((L : ℝ) * Z) ^ 6 := by p2m_close @P2MRelease.sol_HigherCarmichael_prime_in_class

end HigherCarmichael
