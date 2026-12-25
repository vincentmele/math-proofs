import Mathlib
import Batteries.Tactic.Lemma
import Definitions.Def_SWPort_001
import P2MRelease.Close
import Proofs.Sol_SWPort_Davenport_logDeriv_LFunction_region_bound

section

namespace SWPort

open Finset DirichletCharacter Vino Davenport

set_option maxHeartbeats 2000000 in
open Classical in
theorem _root_.SWPort.Davenport.logDeriv_LFunction_region_bound (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (E : Set ℂ),
        IsExceptionalSet c χ E →
          (∀ z ∈ E, (analyticOrderNatAt (DirichletCharacter.LFunction χ) z : ℝ)
              ≤ C * Real.log (2 * q)) ∧
          ∀ s : ℂ, InRegion (c / 4) q s → 3 / 4 ≤ s.re → s ≠ 1 → s ∉ E →
            ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s
                + (if χ = 1 then 1 / (s - 1) else 0)
                - ∑ᶠ z ∈ E, (analyticOrderNatAt (DirichletCharacter.LFunction χ) z : ℂ) / (s - z)‖
              ≤ C * Real.log ((q : ℝ) * (|s.im| + 2)) ^ 2 := by
  p2m_close @P2MRelease.sol_SWPort_Davenport_logDeriv_LFunction_region_bound

end SWPort
end
