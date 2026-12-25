import Mathlib
import Batteries.Tactic.Lemma
import Definitions.Def_SWPort_001
import P2MRelease.Close
import Proofs.Sol_SWPort_Davenport_psi_char_of_region

section

namespace SWPort

open Finset DirichletCharacter Vino Davenport

set_option maxHeartbeats 1000000 in
open Classical in
theorem _root_.SWPort.Davenport.psi_char_of_region (c : ℝ) (hc : 0 < c) :
    ∃ c₁ c₂ C : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < C ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (E : Set ℂ),
        IsExceptionalSet c χ E →
        ∀ N : ℕ, 2 ≤ N → (q : ℝ) ≤ Real.exp (c₂ * Real.sqrt (Real.log N)) →
          ‖vmSumChar q χ N - (if χ = 1 then (N : ℂ) else 0)
              + ∑ᶠ z ∈ E, (N : ℂ) ^ z / z‖
            ≤ C * N * Real.exp (-c₁ * Real.sqrt (Real.log N)) := by
  p2m_close @P2MRelease.sol_SWPort_Davenport_psi_char_of_region

end SWPort
end
