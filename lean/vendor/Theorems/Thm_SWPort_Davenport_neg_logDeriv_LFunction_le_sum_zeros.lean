/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `SWPort.Davenport.neg_logDeriv_LFunction_le_sum_zeros`, Prove2Me theorem f673f2a9-1f2f-4f34-8634-5b5caeab7562
  https://prove2.me/theorems/f673f2a9-1f2f-4f34-8634-5b5caeab7562
Statement by dbenbenn, published 2026-10-08 19:21 UTC.
Proof used: accepted submission 8f70131d-5596-4193-919a-417f1b4b9699 by dbenbenn,
  submitted 2026-10-08 19:24 UTC, accepted 2026-10-08 19:27 UTC;
  its module is `vendor/Proofs/Sol_SWPort_Davenport_neg_logDeriv_LFunction_le_sum_zeros.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-10-08 19:21 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_SWPort_Davenport_neg_logDeriv_LFunction_le_sum_zeros`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Batteries.Tactic.Lemma
import P2MRelease.Close
import Proofs.Sol_SWPort_Davenport_neg_logDeriv_LFunction_le_sum_zeros

section

namespace SWPort

open Finset MeasureTheory Set Complex Filter Topology Asymptotics

set_option linter.unusedSectionVars false

open Classical in
theorem _root_.SWPort.Davenport.neg_logDeriv_LFunction_le_sum_zeros :
    ∃ c : ℝ, 0 < c ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
        ∀ s : ℂ, 1 < s.re → s.re ≤ 2 →
          ∀ Z : Multiset ℂ, (∀ ρ ∈ Z, ‖ρ - s‖ ≤ 1 / 2) →
            (∀ ρ : ℂ, (Z.count ρ : ℕ∞) ≤ analyticOrderAt (DirichletCharacter.LFunction χ) ρ) →
              (-(deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s)).re
                ≤ c * Real.log ((q : ℝ) * (|s.im| + 2))
                    - (Z.map fun ρ => (1 / (s - ρ)).re).sum := by
  p2m_close @P2MRelease.sol_SWPort_Davenport_neg_logDeriv_LFunction_le_sum_zeros

end SWPort
end
