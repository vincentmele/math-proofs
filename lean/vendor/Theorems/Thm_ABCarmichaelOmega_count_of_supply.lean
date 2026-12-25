import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_count_of_supply
open ABCarmichael

namespace ABCarmichaelOmega

theorem count_of_supply (hGRH : GRHStatement) (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0)
    (α : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (hS : Supply 1 a b.natAbs α)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
      (R : ℝ) ^ ((1 / α - 1 - ε) * R) ≤ countExact a b ((R : ℝ) ^ ((R : ℝ) / α)) R := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_count_of_supply

end ABCarmichaelOmega
