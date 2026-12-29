/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `SWPort.Davenport.zeta_zero_free_region`, Prove2Me theorem f054cd95-77a2-429b-8dc8-31b38c607856
  https://prove2.me/theorems/f054cd95-77a2-429b-8dc8-31b38c607856
Statement by dbenbenn, published 2026-10-08 19:21 UTC.
Proof used: accepted submission dc0549e1-d469-4a08-a0a3-ec60c0d1b76e by dbenbenn,
  submitted 2026-10-08 19:24 UTC, accepted 2026-10-08 19:27 UTC;
  its module is `vendor/Proofs/Sol_SWPort_Davenport_zeta_zero_free_region.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-10-08 19:21 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_SWPort_Davenport_zeta_zero_free_region`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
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
