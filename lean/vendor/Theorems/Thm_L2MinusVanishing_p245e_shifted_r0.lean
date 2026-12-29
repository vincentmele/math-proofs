/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.p245e_shifted_r0`, Prove2Me theorem fedeedba-431f-5403-b1ad-33090a82f14c
  https://prove2.me/theorems/fedeedba-431f-5403-b1ad-33090a82f14c
Statement by vincentmele, published 2026-12-27 01:33 UTC.
Proof used: accepted submission a0be7c6f-6e85-4116-8d04-3434f9490fe5 by vincentmele,
  submitted 2026-12-27 02:05 UTC, accepted 2026-12-27 02:08 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_p245e_shifted_r0.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 01:33 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_p245e_shifted_r0`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_p245e_shifted_r0

namespace L2MinusVanishing

theorem p245e_shifted_r0 : ∃ t₂ : ℝ, 2 ≤ t₂ ∧ ∀ t : ℝ, t₂ ≤ t →
    CondR0 (shiftedSeq t) {p : ℕ | 5 ≤ p} omegaShifted (li t / 2) 3 (5 / 2) := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_p245e_shifted_r0

end L2MinusVanishing
