import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186cq_window
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem p186cq_window  (C : ℝ) (hC : 0 ≤ C) {M : ℕ} [NeZero M] (ξ : DirichletCharacter ℂ M)
    (hdy : ∀ x : ℝ, 4 ≤ x →
      ‖∑ r ∈ (Finset.range (⌊x⌋₊ + 1)).filter
          (fun r : ℕ => Nat.Prime r ∧ x / 2 < (r : ℝ) ∧ (r : ℝ) ≤ x), ξ (r : ZMod M) -
        (if ξ = 1 then ((∫ v in x / 2..x, (Real.log v)⁻¹ : ℝ) : ℂ) else 0)‖ ≤
        C * Real.sqrt x * Real.log ((M : ℝ) * x))
    (X : ℝ) (hX : 10 ≤ X) :
    ‖∑ q ∈ (Finset.range (⌊X⌋₊ + 1)).filter
          (fun q : ℕ => Nat.Prime q ∧ 0.55 * X < (q : ℝ) ∧ (q : ℝ) < 0.95 * X), ξ (q : ZMod M) -
        (if ξ = 1 then ((∫ v in 0.55 * X..0.95 * X, (Real.log v)⁻¹ : ℝ) : ℂ) else 0)‖ ≤
      (40 + 8 * C) * Real.sqrt X * Real.log ((M : ℝ) * X) := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186cq_window

end ABCarmichael
