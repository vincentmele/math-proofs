/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246m_pnt`, Prove2Me theorem 25eea60d-44d0-5db6-8a4d-158ebdcc98cb
  https://prove2.me/theorems/25eea60d-44d0-5db6-8a4d-158ebdcc98cb
Statement by vincentmele, published 2026-12-29 17:43 UTC.
Proof used: accepted submission ef674dae-5160-46fa-98b1-6f8b430ff86f by vincentmele,
  submitted 2026-12-29 17:46 UTC, accepted 2026-12-29 17:48 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246m_pnt.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 17:43 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246m_pnt`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246m_pnt

namespace LarsenShiftedCarmichael

theorem p246m_pnt (A : ℕ) :
    ∃ C W₀ : ℝ, ∀ w : ℝ, W₀ ≤ w →
      |(Nat.primeCounting ⌊w⌋₊ : ℝ) - ∫ t in (2 : ℝ)..w, 1 / Real.log t| ≤
        C * w / Real.log w ^ A := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246m_pnt

end LarsenShiftedCarmichael
