/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `SWPort.Davenport.siegel_zero`, Prove2Me theorem 703d9f34-e4b4-4bcb-9450-6a3b28aa0d64
  https://prove2.me/theorems/703d9f34-e4b4-4bcb-9450-6a3b28aa0d64
Statement by dbenbenn, published 2026-10-08 19:21 UTC.
Proof used: accepted submission 65e29b83-d7b9-466d-8a52-9bab89bd3b95 by dbenbenn,
  submitted 2026-10-08 20:33 UTC, accepted 2026-10-08 20:39 UTC;
  its module is `vendor/Proofs/Sol_SWPort_Davenport_siegel_zero.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-10-08 19:21 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_SWPort_Davenport_siegel_zero`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Batteries.Tactic.Lemma
import P2MRelease.Close
import Proofs.Sol_SWPort_Davenport_siegel_zero

section

namespace SWPort

open Finset DirichletCharacter

theorem _root_.SWPort.Davenport.siegel_zero (ε : ℝ) (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        χ.IsQuadratic → χ ≠ 1 → χ.IsPrimitive →
          ∀ σ : ℝ, 1 - C * (q : ℝ) ^ (-ε) < σ →
            DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0 := by
  p2m_close @P2MRelease.sol_SWPort_Davenport_siegel_zero

end SWPort
end
