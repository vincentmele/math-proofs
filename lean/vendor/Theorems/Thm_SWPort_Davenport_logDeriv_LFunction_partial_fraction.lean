/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `SWPort.Davenport.logDeriv_LFunction_partial_fraction`, Prove2Me theorem d5a79704-2d17-4acd-bf91-80ec20436839
  https://prove2.me/theorems/d5a79704-2d17-4acd-bf91-80ec20436839
Statement by dbenbenn, published 2026-10-08 19:21 UTC.
Proof used: accepted submission ba063564-f13a-4dfd-b3ff-ce452ed8dd4b by dbenbenn,
  submitted 2026-10-08 19:24 UTC, accepted 2026-10-08 19:27 UTC;
  its module is `vendor/Proofs/Sol_SWPort_Davenport_logDeriv_LFunction_partial_fraction.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-10-08 19:21 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_SWPort_Davenport_logDeriv_LFunction_partial_fraction`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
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
