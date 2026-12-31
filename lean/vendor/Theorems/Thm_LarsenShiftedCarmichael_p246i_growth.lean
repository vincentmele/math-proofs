/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246i_growth`, Prove2Me theorem 93015652-6bc2-54ef-82ce-cf1b2386b6d3
  https://prove2.me/theorems/93015652-6bc2-54ef-82ce-cf1b2386b6d3
Statement by vincentmele, published 2026-12-30 07:35 UTC.
Proof used: accepted submission 882969b1-37f7-4d20-8737-68e1f393324b by vincentmele,
  submitted 2026-12-30 07:55 UTC, accepted 2026-12-30 07:57 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246i_growth.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 07:35 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246i_growth`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246i_growth

namespace LarsenShiftedCarmichael

theorem p246i_growth (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : Module.finrank ℚ K = n)
    (R : ℂ → ℂ) (hR : Differentiable ℂ R)
    (hRz : ∀ s : ℂ, 1 < s.re → R s = (s - 1) * NumberField.dedekindZeta K s) :
    ∃ C : ℝ, ∀ s : ℂ, (-1 / 4 : ℝ) ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| →
      ‖R s‖ ≤ C * |s.im| ^ ((n : ℝ) + 3 / 4) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246i_growth

end LarsenShiftedCarmichael
