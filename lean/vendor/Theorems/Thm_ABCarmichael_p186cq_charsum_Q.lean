import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186cq_charsum_Q
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem p186cq_charsum_Q  (k₀ f : ℕ) [NeZero k₀] [NeZero f] (A : Finset (ZMod k₀))
    (hA : ∀ t ∈ A, IsUnit t) (W : Finset ℕ) (χ : DirichletCharacter ℂ f) (hχ : χ.IsPrimitive)
    (hf : ¬ f ∣ k₀) (Mmax E : ℝ) (hM : (f : ℝ) * k₀ ≤ Mmax)
    (hW0 : ∀ (M : ℕ) [NeZero M] (ξ : DirichletCharacter ℂ M), ξ ≠ 1 → (M : ℝ) ≤ Mmax →
      ‖∑ q ∈ W, ξ (q : ZMod M)‖ ≤ E) :
    ‖∑ q ∈ W.filter (fun q : ℕ => (q : ZMod k₀) ∈ A), χ (q : ZMod f)‖ ≤ A.card * E := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186cq_charsum_Q

end ABCarmichael
