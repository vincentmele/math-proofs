/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `SWPort.Davenport.zero_free_region`, Prove2Me theorem cf5fec90-27e4-4617-a6fe-2dd0eef76a4d
  https://prove2.me/theorems/cf5fec90-27e4-4617-a6fe-2dd0eef76a4d
Statement by dbenbenn, published 2026-10-08 19:22 UTC.
Proof used: accepted submission 9c264678-f339-4c65-a201-62a3caa313c1 by dbenbenn,
  submitted 2026-10-08 20:33 UTC, accepted 2026-10-08 20:38 UTC;
  its module is `vendor/Proofs/Sol_SWPort_Davenport_zero_free_region.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-10-08 19:22 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_SWPort_Davenport_zero_free_region`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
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
