/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.p245j_qw_bounds`, Prove2Me theorem 5a312c71-cdbe-572c-ab7b-21eedd06b907
  https://prove2.me/theorems/5a312c71-cdbe-572c-ab7b-21eedd06b907
Statement by vincentmele, published 2026-12-27 03:23 UTC.
Proof used: accepted submission 56980cbf-fd04-45cb-8afe-2d30617bfa41 by vincentmele,
  submitted 2026-12-27 03:24 UTC, accepted 2026-12-27 03:26 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_p245j_qw_bounds.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 03:23 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_p245j_qw_bounds`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import Definitions.Def_L2MinusVanishingV2
import Theorems.Thm_L2MinusVanishing_p245j_ap_window
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_p245j_qw_bounds

namespace L2MinusVanishing

theorem p245j_qw_bounds :
    ∃ w₀ : ℝ, ∀ w : ℝ, w₀ ≤ w →
      (qw w).Prime ∧ qw w % 40 = 21 ∧ w < (qw w : ℝ) ∧ (qw w : ℝ) ≤ 2 * w := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_p245j_qw_bounds

end L2MinusVanishing
