import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_supply_in_class
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem supply_in_class (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (ha : a ≠ 0) (hca : IsCoprime (c : ℤ) a)
    (k₁ : ℕ) (hk₁ : 1 ≤ k₁) (r : ℤ) (hr : IsCoprime r (k₁ : ℤ)) (β : ℝ) (hβ : beta0 < β)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, x ^ (1 - ε) ≤
      ({p : ℕ | p.Prime ∧ x < p ∧ (p : ℝ) ≤ 2 * x ∧ (p : ℤ) ≡ r [ZMOD k₁] ∧
        ∀ q ∈ ((c : ℤ) * p - a).natAbs.primeFactors, (q : ℝ) ≤ x ^ β}.ncard : ℝ) := by
  p2m_close @P2MRelease.sol_ABCarmichael_supply_in_class

end ABCarmichael
