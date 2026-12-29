/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.p245j_li_bounds`, Prove2Me theorem 98c472fc-fb58-5aa6-861d-ddb3c155cd78
  https://prove2.me/theorems/98c472fc-fb58-5aa6-861d-ddb3c155cd78
Statement by vincentmele, published 2026-12-27 03:07 UTC.
Proof used: accepted submission 79e9909a-40cc-448b-8416-6ecbeac5eb4a by vincentmele,
  submitted 2026-12-27 03:16 UTC, accepted 2026-12-27 03:16 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_p245j_li_bounds.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 03:07 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_p245j_li_bounds`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_p245j_li_bounds

namespace L2MinusVanishing

theorem p245j_li_bounds :
    ∃ T : ℝ, ∀ t : ℝ, T ≤ t →
      li t ≤ t / Real.log t * (1 + 1000 / Real.log t) ∧ Real.sqrt t ≤ li t / 2 := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_p245j_li_bounds

end L2MinusVanishing
