import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_least_exact_omega_log_loss
open ABCarmichael

namespace ABCarmichaelOmega

theorem least_exact_omega_log_loss (hGRH : GRHStatement) (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0)
    (α : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (C : ℝ) (hC : 1 ≤ C)
    (hSplus : ∀ᶠ x : ℝ in Filter.atTop,
      x / (Real.log x) ^ C ≤ (supplyCount 1 a b.natAbs α x : ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∃ S : ℕ, IsLeast {n : ℕ | IsABCarmichael a b n ∧ Nat.Coprime n (2 * a * b).natAbs ∧
          n.primeFactors.card = k} S ∧
        ∑ i ∈ Finset.range k, Real.log ((Nat.nth Nat.Prime i : ℕ) : ℝ) ≤ Real.log (S : ℝ) ∧
        Real.log (S : ℝ) ≤ ∑ i ∈ Finset.range k, Real.log ((Nat.nth Nat.Prime i : ℕ) : ℝ) +
          (C - 1 + ε) * (k : ℝ) * Real.log (Real.log (k : ℝ)) := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_least_exact_omega_log_loss

end ABCarmichaelOmega
