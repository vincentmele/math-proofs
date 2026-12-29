/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `SWPort.Davenport.logDeriv_LFunction_region_bound`, Prove2Me theorem 884918dd-54a9-4609-8b7d-ed4b88d38526
  https://prove2.me/theorems/884918dd-54a9-4609-8b7d-ed4b88d38526
Statement by dbenbenn, published 2026-10-08 19:22 UTC.
Proof used: accepted submission 77f08902-9e91-4862-bf52-1185c34eaae0 by dbenbenn,
  submitted 2026-10-08 20:33 UTC, accepted 2026-10-08 20:39 UTC;
  its module is `vendor/Proofs/Sol_SWPort_Davenport_logDeriv_LFunction_region_bound.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-10-08 19:22 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_SWPort_Davenport_logDeriv_LFunction_region_bound`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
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
