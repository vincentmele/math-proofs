/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.p245d_kappa_prod_hi`, Prove2Me theorem 83570922-b335-5f49-94ff-d91dcabc0521
  https://prove2.me/theorems/83570922-b335-5f49-94ff-d91dcabc0521
Statement by vincentmele, published 2026-12-27 01:33 UTC.
Proof used: accepted submission d866ca53-7c56-4b39-b76e-784928600746 by vincentmele,
  submitted 2026-12-27 01:52 UTC, accepted 2026-12-27 01:55 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_p245d_kappa_prod_hi.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 01:33 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_p245d_kappa_prod_hi`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_p245d_kappa_prod_hi

namespace L2MinusVanishing

theorem p245d_kappa_prod_hi :
    ∏ ℓ ∈ Finset.range 1024, (if ℓ.Prime ∧ 5 ≤ ℓ then (ℓ : ℝ) ^ 2 * ((ℓ : ℝ) - 3) / ((ℓ : ℝ) - 1) ^ 3 else 1) < 636 / 1000 := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_p245d_kappa_prod_hi

end L2MinusVanishing
