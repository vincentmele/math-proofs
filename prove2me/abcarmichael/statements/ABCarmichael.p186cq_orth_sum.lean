import Mathlib
import Definitions.Def_ABCarmichael
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem p186cq_orth_sum  (k₀ : ℕ) [NeZero k₀] (A : Finset (ZMod k₀)) (hA : ∀ t ∈ A, IsUnit t)
    (W : Finset ℕ) (F : ℕ → ℂ) :
    (Nat.totient k₀ : ℂ) * ∑ q ∈ W.filter (fun q : ℕ => (q : ZMod k₀) ∈ A), F q =
      ∑ t ∈ A, ∑ ψ : DirichletCharacter ℂ k₀, ψ t⁻¹ * ∑ q ∈ W, ψ (q : ZMod k₀) * F q := by
  sorry

end ABCarmichael
