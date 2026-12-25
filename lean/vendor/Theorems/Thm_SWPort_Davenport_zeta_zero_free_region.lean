import Mathlib
import Batteries.Tactic.Lemma
import P2MRelease.Close
import Proofs.Sol_SWPort_Davenport_zeta_zero_free_region

section

namespace SWPort

set_option linter.unusedVariables false

open Complex

theorem _root_.SWPort.Davenport.zeta_zero_free_region : ∃ c : ℝ, 0 < c ∧
    ∀ s : ℂ, s ≠ 1 → 1 - c / Real.log (|s.im| + 2) ≤ s.re → riemannZeta s ≠ 0 := by
  p2m_close @P2MRelease.sol_SWPort_Davenport_zeta_zero_free_region

end SWPort
end
