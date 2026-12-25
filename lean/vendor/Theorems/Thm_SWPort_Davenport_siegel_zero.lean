import Mathlib
import Batteries.Tactic.Lemma
import P2MRelease.Close
import Proofs.Sol_SWPort_Davenport_siegel_zero

section

namespace SWPort

open Finset DirichletCharacter

theorem _root_.SWPort.Davenport.siegel_zero (ε : ℝ) (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        χ.IsQuadratic → χ ≠ 1 → χ.IsPrimitive →
          ∀ σ : ℝ, 1 - C * (q : ℝ) ^ (-ε) < σ →
            DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0 := by
  p2m_close @P2MRelease.sol_SWPort_Davenport_siegel_zero

end SWPort
end
