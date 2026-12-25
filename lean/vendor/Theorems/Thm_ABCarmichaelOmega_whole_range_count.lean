import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_whole_range_count
open ABCarmichael

namespace ABCarmichaelOmega

theorem whole_range_count (hGRH : GRHStatement) (c : ℕ) (hc : 1 ≤ c) (a u v : ℤ)
    (ha : a ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (M₀ : ℕ) (hM₀ : 1 ≤ M₀)
    (hM₀uv : Nat.Coprime M₀ (u * v).natAbs)
    (α : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (hS : Supply c a (u * v).natAbs α)
    (ε : ℝ) (hε : 0 < ε) (η : ℝ) (hη : 0 < η) (hαεη : α + ε ≤ 1 - η) :
    ∃ X₁ : ℝ, ∀ X : ℝ, X₁ ≤ X → ∀ R : ℕ,
      (α + ε) * (Real.log X / Real.log (Real.log X)) ≤ R →
      (R : ℝ) ≤ (1 - η) * (Real.log X / Real.log (Real.log X)) →
      X ^ (1 - (R : ℝ) * Real.log (Real.log X) / Real.log X - ε) ≤
        ({n : ℕ | Squarefree n ∧ (n : ℝ) ≤ X ∧ n.primeFactors.card = R ∧
          ∀ p ∈ n.primeFactors, Int.gcd ((c : ℤ) * p - a) (u * v) = 1 ∧
            ((Nat.lcm M₀ ((c : ℤ) * p - a).natAbs : ℕ) : ℤ) ∣ v * n - u}.ncard : ℝ) := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_whole_range_count

end ABCarmichaelOmega
