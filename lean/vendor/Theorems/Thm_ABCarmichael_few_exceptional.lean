import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_few_exceptional
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem few_exceptional (hGRH : GRHStatement) :
    ∃ C₁ X₀ : ℝ, 1 ≤ C₁ ∧ ∀ X : ℝ, X₀ ≤ X →
    ∀ k₀ : ℕ, 1 ≤ k₀ → ∀ A : Set (ZMod k₀), A.Nonempty → (∀ t ∈ A, IsUnit t) →
    ∀ P : Finset ℕ, (∀ p ∈ P, IsAdmissible k₀ A p ∧ Real.sqrt X < p ∧ (p : ℝ) ≤ X) →
    ∀ D η : ℝ, X ≤ D → 0 < η → η ≤ 1 / 3 →
    10 ^ 4 * C₁ * (Nat.totient k₀ : ℝ) *
        (Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D * k₀)) ≤ η ^ 2 * P.card →
    ((exceptionalChars P D η).ncard : ℝ) ≤ 15 * X / (η ^ 2 * P.card * Real.log X) := by
  p2m_close @P2MRelease.sol_ABCarmichael_few_exceptional

end ABCarmichael
