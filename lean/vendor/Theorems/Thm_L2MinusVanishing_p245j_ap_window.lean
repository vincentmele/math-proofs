/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.p245j_ap_window`, Prove2Me theorem f3279ec0-80bc-523d-8b11-970cfdef0554
  https://prove2.me/theorems/f3279ec0-80bc-523d-8b11-970cfdef0554
Statement by vincentmele, published 2026-12-27 03:19 UTC.
Proof used: accepted submission a3facea3-fee8-4175-8c64-d195311b2079 by vincentmele,
  submitted 2026-12-27 03:21 UTC, accepted 2026-12-27 03:22 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_p245j_ap_window.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 03:19 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_p245j_ap_window`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import Theorems.Thm_L2MinusVanishing_lemma_4_5_siegel_walfisz_pi
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_p245j_ap_window

namespace L2MinusVanishing

theorem p245j_ap_window (q : ℕ) (a : ℤ) (hq : 1 ≤ q) (ha : IsCoprime a (q : ℤ)) :
    ∃ w₀ : ℝ, ∀ w : ℝ, w₀ ≤ w →
      ∃ p : ℕ, p.Prime ∧ (p : ℤ) ≡ a [ZMOD q] ∧ w < (p : ℝ) ∧ (p : ℝ) ≤ 2 * w := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_p245j_ap_window

end L2MinusVanishing
