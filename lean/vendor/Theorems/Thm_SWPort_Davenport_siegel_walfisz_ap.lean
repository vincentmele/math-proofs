/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `SWPort.Davenport.siegel_walfisz_ap`, Prove2Me theorem 49f1274c-362f-4657-98b2-44f7ce4ae50e
  https://prove2.me/theorems/49f1274c-362f-4657-98b2-44f7ce4ae50e
Statement by dbenbenn, published 2026-10-08 19:23 UTC.
Proof used: accepted submission 81593c60-fedd-42b2-9d93-584a56da2a6e by dbenbenn,
  submitted 2026-10-08 20:43 UTC, accepted 2026-10-08 20:46 UTC;
  its module is `vendor/Proofs/Sol_SWPort_Davenport_siegel_walfisz_ap.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-10-08 19:23 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_SWPort_Davenport_siegel_walfisz_ap`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Batteries.Tactic.Lemma
import Definitions.Def_SWPort_001
import P2MRelease.Close
import Proofs.Sol_SWPort_Davenport_siegel_walfisz_ap

section

namespace SWPort

open Finset

open Classical in
theorem _root_.SWPort.Davenport.siegel_walfisz_ap (A : ℝ) (hA : 0 < A) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (N q a : ℕ), 2 ≤ N → 1 ≤ q → (q : ℝ) ≤ Real.log N ^ A → Nat.Coprime a q →
        |Davenport.psiAP N q a - (N : ℝ) / (Nat.totient q : ℝ)|
          ≤ C * N * Real.exp (-c * Real.sqrt (Real.log N)) := by
  p2m_close @P2MRelease.sol_SWPort_Davenport_siegel_walfisz_ap

end SWPort
end
