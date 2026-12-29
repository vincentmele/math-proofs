/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `SWPort.Davenport.psi_char_of_region`, Prove2Me theorem 5b54cbc4-e957-46aa-a69d-ba8d97fef7f7
  https://prove2.me/theorems/5b54cbc4-e957-46aa-a69d-ba8d97fef7f7
Statement by dbenbenn, published 2026-10-08 19:22 UTC.
Proof used: accepted submission b4206d41-cfac-4f09-9ee0-3e101b8c4a99 by dbenbenn,
  submitted 2026-10-08 20:33 UTC, accepted 2026-10-08 20:41 UTC;
  its module is `vendor/Proofs/Sol_SWPort_Davenport_psi_char_of_region.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-10-08 19:22 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_SWPort_Davenport_psi_char_of_region`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Batteries.Tactic.Lemma
import Definitions.Def_SWPort_001
import P2MRelease.Close
import Proofs.Sol_SWPort_Davenport_psi_char_of_region

section

namespace SWPort

open Finset DirichletCharacter Vino Davenport

set_option maxHeartbeats 1000000 in
open Classical in
theorem _root_.SWPort.Davenport.psi_char_of_region (c : ℝ) (hc : 0 < c) :
    ∃ c₁ c₂ C : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < C ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (E : Set ℂ),
        IsExceptionalSet c χ E →
        ∀ N : ℕ, 2 ≤ N → (q : ℝ) ≤ Real.exp (c₂ * Real.sqrt (Real.log N)) →
          ‖vmSumChar q χ N - (if χ = 1 then (N : ℂ) else 0)
              + ∑ᶠ z ∈ E, (N : ℂ) ^ z / z‖
            ≤ C * N * Real.exp (-c₁ * Real.sqrt (Real.log N)) := by
  p2m_close @P2MRelease.sol_SWPort_Davenport_psi_char_of_region

end SWPort
end
