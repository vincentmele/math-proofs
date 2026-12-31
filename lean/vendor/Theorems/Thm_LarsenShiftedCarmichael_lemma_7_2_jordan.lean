/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.lemma_7_2_jordan`, Prove2Me theorem 271e4d32-5d06-54f5-a6f8-28e2f739a1eb
  https://prove2.me/theorems/271e4d32-5d06-54f5-a6f8-28e2f739a1eb
Statement by vincentmele, published 2026-12-27 18:47 UTC.
Proof used: accepted submission f3e9dc46-4696-442a-b7dc-e3e717468b61 by vincentmele,
  submitted 2026-12-28 01:19 UTC, accepted 2026-12-28 01:20 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_lemma_7_2_jordan.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 18:47 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_lemma_7_2_jordan`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_lemma_7_2_jordan

namespace LarsenShiftedCarmichael

theorem lemma_7_2_jordan (ε : ℝ) (h₀ : 0 ≤ ε) (h₁ : ε ≤ 1) (u : ℝ) :
    ‖((1 - ε : ℝ) : ℂ) + (ε : ℂ) * ephase u‖ ≤ Real.exp (-(8 * ε * (1 - ε) * distNearestInt u ^ 2)) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_lemma_7_2_jordan

end LarsenShiftedCarmichael
