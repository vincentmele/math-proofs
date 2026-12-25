import Mathlib
import Batteries.Tactic.Lemma
import P2MRelease.Close
import Proofs.Sol_SWPort_Davenport_neg_logDeriv_trivChar_le_pole

section

namespace SWPort

set_option linter.unusedVariables false

open Complex

theorem _root_.SWPort.Davenport.neg_logDeriv_trivChar_le_pole : ∃ c : ℝ, 0 < c ∧
    ∀ (q : ℕ) [NeZero q] (s : ℂ), 1 < s.re → s.re ≤ 2 →
      (-(deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q)) s
          / DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) s)).re
        ≤ (1 / (s - 1)).re + c * Real.log ((q : ℝ) * (|s.im| + 2)) := by
  p2m_close @P2MRelease.sol_SWPort_Davenport_neg_logDeriv_trivChar_le_pole

end SWPort
end
