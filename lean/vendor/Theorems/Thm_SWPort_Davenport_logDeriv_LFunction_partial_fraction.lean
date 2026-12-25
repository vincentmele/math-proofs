import Mathlib
import Batteries.Tactic.Lemma
import P2MRelease.Close
import Proofs.Sol_SWPort_Davenport_logDeriv_LFunction_partial_fraction

section

namespace SWPort

open Finset MeasureTheory Set Complex Filter Topology Asymptotics

set_option linter.unusedSectionVars false

theorem _root_.SWPort.Davenport.logDeriv_LFunction_partial_fraction :
    ∃ C : ℝ, 0 < C ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ t : ℝ,
        ∃ Z : Finset ℂ,
          (↑Z = {ρ ∈ Metric.closedBall (2 + t * Complex.I) (3 / 2) |
                  DirichletCharacter.LFunction χ ρ = 0}) ∧
          (∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ))
              ≤ C * Real.log ((q : ℝ) * (|t| + 2)) ∧
          ∀ s ∈ Metric.closedBall (2 + t * Complex.I) (7 / 5),
            DirichletCharacter.LFunction χ s ≠ 0 →
              ‖logDeriv (DirichletCharacter.LFunction χ) s
                  - ∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / (s - ρ)‖
                ≤ C * Real.log ((q : ℝ) * (|t| + 2)) := by
  p2m_close @P2MRelease.sol_SWPort_Davenport_logDeriv_LFunction_partial_fraction

end SWPort
end
