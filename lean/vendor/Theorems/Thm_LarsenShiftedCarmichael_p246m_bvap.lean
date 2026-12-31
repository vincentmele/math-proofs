/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246m_bvap`, Prove2Me theorem 4a2cd53f-1188-5580-aafc-f38cfa491df7
  https://prove2.me/theorems/4a2cd53f-1188-5580-aafc-f38cfa491df7
Statement by vincentmele, published 2026-12-29 17:45 UTC.
Proof used: accepted submission 477588a6-52e4-49d1-8bea-05a7d3305181 by vincentmele,
  submitted 2026-12-29 17:55 UTC, accepted 2026-12-29 17:56 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246m_bvap.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 17:45 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246m_bvap`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246m_bvap

namespace LarsenShiftedCarmichael

theorem p246m_bvap (A : ℕ) (κ : ℝ) (hκ : 0 < κ) :
    ∃ C Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → ∀ Q : ℝ, Q ≤ Y ^ ((1 : ℝ) / 2 - κ) →
      ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, apError Y q ≤ C * Y / Real.log Y ^ A := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246m_bvap

end LarsenShiftedCarmichael
