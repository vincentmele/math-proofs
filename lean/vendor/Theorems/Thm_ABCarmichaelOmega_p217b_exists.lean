import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_p217b_exists
open ABCarmichael

namespace ABCarmichaelOmega

theorem p217b_exists (hGRH : GRHStatement) (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0)
    (α : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (hS : Supply 1 a b.natAbs α)
    (η : ℝ) (hη₀ : 0 < η) (hη₁ : η < 1) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∃ n : ℕ, IsABCarmichael a b n ∧ Nat.Coprime n (2 * a * b).natAbs ∧ n.primeFactors.card = k ∧
        (n : ℝ) ≤ (k : ℝ) ^ ((k : ℝ) / (1 - η)) := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_p217b_exists

end ABCarmichaelOmega
