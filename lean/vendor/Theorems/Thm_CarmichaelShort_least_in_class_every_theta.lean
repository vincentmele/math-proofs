import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
import P2MRelease.Close
import Proofs.Sol_CarmichaelShort_least_in_class_every_theta
open Real Filter
open scoped Topology

namespace CarmichaelShort

theorem least_in_class_every_theta (hGRH : ABCarmichael.GRHStatement)
    (hS : ∀ θ : ℝ, 0 < θ → SupplyOne θ) (ε : ℝ) (hε : 0 < ε) :
    ∃ τ : ℝ, 2 < τ ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ a : ℤ, Int.gcd a m = 1 →
      a ≡ 1 [ZMOD (smoothPart m (Real.log m ^ τ) : ℤ)] →
      ∃ n : ℕ, IsCarmichael n ∧ (n : ℤ) ≡ a [ZMOD m] ∧ (n : ℝ) ≤ (m : ℝ) ^ (2 + ε) := by
  p2m_close @P2MRelease.sol_CarmichaelShort_least_in_class_every_theta

end CarmichaelShort
