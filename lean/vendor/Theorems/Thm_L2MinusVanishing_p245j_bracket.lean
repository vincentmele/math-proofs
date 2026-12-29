/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.p245j_bracket`, Prove2Me theorem 18f33366-6564-5a61-9e5c-8cf3530a7753
  https://prove2.me/theorems/18f33366-6564-5a61-9e5c-8cf3530a7753
Statement by vincentmele, published 2026-12-27 03:06 UTC.
Proof used: accepted submission 91da3dfa-ddf8-46d9-942f-96867789dc8c by vincentmele,
  submitted 2026-12-27 03:15 UTC, accepted 2026-12-27 03:16 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_p245j_bracket.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 03:06 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_p245j_bracket`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_p245j_bracket

namespace L2MinusVanishing

theorem p245j_bracket :
    ∃ u₁ : ℝ, ∀ u : ℝ, u₁ ≤ u →
      1 ≤ Real.log u - Real.log (Real.log (3 * u)) - Real.log 4 - 2 := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_p245j_bracket

end L2MinusVanishing
