import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186cq_orth_sum
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem p186cq_orth_sum  (k₀ : ℕ) [NeZero k₀] (A : Finset (ZMod k₀)) (hA : ∀ t ∈ A, IsUnit t)
    (W : Finset ℕ) (F : ℕ → ℂ) :
    (Nat.totient k₀ : ℂ) * ∑ q ∈ W.filter (fun q : ℕ => (q : ZMod k₀) ∈ A), F q =
      ∑ t ∈ A, ∑ ψ : DirichletCharacter ℂ k₀, ψ t⁻¹ * ∑ q ∈ W, ψ (q : ZMod k₀) * F q := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186cq_orth_sum

end ABCarmichael
