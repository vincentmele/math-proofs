/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.p245d_euler_gamma`, Prove2Me theorem 23712509-b23d-54d9-9d1a-0e26436b5e02
  https://prove2.me/theorems/23712509-b23d-54d9-9d1a-0e26436b5e02
Statement by vincentmele, published 2026-12-27 01:26 UTC.
Proof used: accepted submission 3fb7a97c-9b7b-4ceb-b7b5-71973c9755a8 by vincentmele,
  submitted 2026-12-27 01:52 UTC, accepted 2026-12-27 01:55 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_p245d_euler_gamma.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 01:26 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_p245d_euler_gamma`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_p245d_euler_gamma

namespace L2MinusVanishing

theorem p245d_euler_gamma :
    (57703 / 100000 : ℝ) < Real.eulerMascheroniConstant ∧ Real.eulerMascheroniConstant < 57735 / 100000 := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_p245d_euler_gamma

end L2MinusVanishing
