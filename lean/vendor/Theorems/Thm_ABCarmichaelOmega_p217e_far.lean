import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_p217e_far
open ABCarmichael

namespace ABCarmichaelOmega

theorem p217e_far (hGRH : GRHStatement) (c : ℕ) (hc : 1 ≤ c) (a u v : ℤ)
    (ha : a ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (M₀ : ℕ) (hM₀ : 1 ≤ M₀)
    (hM₀uv : Nat.Coprime M₀ (u * v).natAbs)
    (α : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (hS : Supply c a (u * v).natAbs α) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ k R : ℕ, 1 ≤ k → (k : ℝ) ≤ Real.log x →
      60 * ((k : ℝ) + 1) * (135 * x / ((supplyCount c a (u * v).natAbs α x : ℝ) * Real.log x)) *
        (0.71 : ℝ) ^ k ≤ 1 →
      x ^ α * Real.log x ≤ R →
      (R : ℝ) * k ≤ 0.015 * ((supplyCount c a (u * v).natAbs α x : ℝ) - 4 * k) →
      (exactOmegaSet c a u v M₀ x R).Nonempty := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_p217e_far

end ABCarmichaelOmega
