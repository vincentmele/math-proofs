/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246g_l2_jr_formula`, Prove2Me theorem 983acd17-f0ad-5696-a640-b3130863b53f
  https://prove2.me/theorems/983acd17-f0ad-5696-a640-b3130863b53f
Statement by vincentmele, published 2026-12-29 17:41 UTC.
Proof used: accepted submission 46d489b8-940e-4731-bd28-b995c33ce906 by vincentmele,
  submitted 2026-12-29 17:47 UTC, accepted 2026-12-29 17:48 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246g_l2_jr_formula.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 17:41 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246g_l2_jr_formula`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_JurkatRichert_JurkatRicher_91a0617e2a42
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246g_l2_jr_formula

namespace LarsenShiftedCarmichael

theorem p246g_l2_jr_formula (t : ℝ) (h2 : 2 ≤ t) (h3 : t ≤ 3) :
    MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965f t =
      2 * Real.exp Real.eulerMascheroniConstant * Real.log (t - 1) / t := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246g_l2_jr_formula

end LarsenShiftedCarmichael
