/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `SWPort.Davenport.neg_logDeriv_trivChar_le_pole`, Prove2Me theorem 5000d393-e33a-4df9-b805-5ca91fa3ad14
  https://prove2.me/theorems/5000d393-e33a-4df9-b805-5ca91fa3ad14
Statement by dbenbenn, published 2026-10-08 19:21 UTC.
Proof used: accepted submission e043bc62-29c4-4721-88f2-1c8ceb770b88 by dbenbenn,
  submitted 2026-10-08 19:24 UTC, accepted 2026-10-08 19:28 UTC;
  its module is `vendor/Proofs/Sol_SWPort_Davenport_neg_logDeriv_trivChar_le_pole.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-10-08 19:21 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_SWPort_Davenport_neg_logDeriv_trivChar_le_pole`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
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
