import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186cq_card_Q
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem p186cq_card_Q  (k₀ : ℕ) [NeZero k₀] (A : Finset (ZMod k₀)) (hA : ∀ t ∈ A, IsUnit t)
    (W : Finset ℕ) (E₁ R₁ : ℝ) (hE : 0 ≤ E₁)
    (hW0 : ∀ ψ : DirichletCharacter ℂ k₀, ψ ≠ 1 → ‖∑ q ∈ W, ψ (q : ZMod k₀)‖ ≤ E₁)
    (hW1 : R₁ ≤ (∑ q ∈ W, (1 : DirichletCharacter ℂ k₀) (q : ZMod k₀)).re) :
    (A.card : ℝ) * (R₁ - (Nat.totient k₀ : ℝ) * E₁) ≤
      (Nat.totient k₀ : ℝ) * ((W.filter (fun q : ℕ => (q : ZMod k₀) ∈ A)).card : ℝ) := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186cq_card_Q

end ABCarmichael
