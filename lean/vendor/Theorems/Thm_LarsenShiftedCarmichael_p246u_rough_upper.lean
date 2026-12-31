/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246u_rough_upper`, Prove2Me theorem 66d78b2f-0f30-55ef-accf-18818d8c3d79
  https://prove2.me/theorems/66d78b2f-0f30-55ef-accf-18818d8c3d79
Statement by vincentmele, published 2026-12-30 02:10 UTC.
Proof used: accepted submission af1b321a-45c5-457a-96ae-94391ba0d950 by vincentmele,
  submitted 2026-12-30 02:15 UTC, accepted 2026-12-30 02:17 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246u_rough_upper.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 02:10 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246u_rough_upper`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246u_rough_upper

namespace LarsenShiftedCarmichael

theorem p246u_rough_upper (ι : ℝ) (hι : 0 < ι) :
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      (((Finset.Icc 1 ⌊x⌋₊).filter fun n => x ^ ι < (n.minFac : ℝ)).card : ℝ) ≤ C * x / Real.log x := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246u_rough_upper

end LarsenShiftedCarmichael
