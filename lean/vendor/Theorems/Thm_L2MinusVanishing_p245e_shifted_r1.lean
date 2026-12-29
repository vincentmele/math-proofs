/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.p245e_shifted_r1`, Prove2Me theorem b9985110-3f3d-577e-bf81-a76648c6719f
  https://prove2.me/theorems/b9985110-3f3d-577e-bf81-a76648c6719f
Statement by vincentmele, published 2026-12-27 01:26 UTC.
Proof used: accepted submission f88f773a-3689-46ea-a758-d97a5f1efa83 by vincentmele,
  submitted 2026-12-27 02:12 UTC, accepted 2026-12-27 02:15 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_p245e_shifted_r1.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 01:26 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_p245e_shifted_r1`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_p245e_shifted_r1

namespace L2MinusVanishing

theorem p245e_shifted_r1 : ∃ t₂ : ℝ, 2 ≤ t₂ ∧ ∀ U' : ℝ, 1 ≤ U' → ∃ C₀ K : ℝ, 0 < C₀ ∧ ∀ t : ℝ, t₂ ≤ t →
    CondR1 (shiftedSeq t) {p : ℕ | 5 ≤ p} omegaShifted (li t / 2) 2 (1 / 2) U' C₀ K := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_p245e_shifted_r1

end L2MinusVanishing
