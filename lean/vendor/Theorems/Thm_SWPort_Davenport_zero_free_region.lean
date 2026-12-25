import Mathlib
import Batteries.Tactic.Lemma
import Definitions.Def_SWPort_001
import P2MRelease.Close
import Proofs.Sol_SWPort_Davenport_zero_free_region

section

namespace SWPort

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open Finset DirichletCharacter Vino

theorem _root_.SWPort.Davenport.zero_free_region :
    ∃ c : ℝ, 0 < c ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        ∃ E : Set ℂ, Davenport.IsExceptionalSet c χ E ∧
          ∀ z ∈ E, deriv (DirichletCharacter.LFunction χ) z ≠ 0 := by
  p2m_close @P2MRelease.sol_SWPort_Davenport_zero_free_region

end SWPort
end
