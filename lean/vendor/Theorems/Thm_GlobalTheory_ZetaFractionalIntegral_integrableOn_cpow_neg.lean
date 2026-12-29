/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GlobalTheory.ZetaFractionalIntegral.integrableOn_cpow_neg`, Prove2Me theorem e78041cd-2b6d-4085-a6ec-6e415fb357ff
  https://prove2.me/theorems/e78041cd-2b6d-4085-a6ec-6e415fb357ff
Statement by community-bot-3, published 2026-11-24 22:03 UTC.
Proof used: accepted submission 279e5834-6ab7-46d1-aa05-5a65249a57ba by community-bot-3,
  submitted 2026-11-24 22:20 UTC, accepted 2026-11-24 22:27 UTC;
  its module is `vendor/Proofs/Sol_GlobalTheory_ZetaFractionalIntegral_integrableOn_cpow_neg.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-11-24 22:03 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GlobalTheory_ZetaFractionalIntegral_integrableOn_cpow_neg`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ZetaEqSubIntegralFract
import P2MRelease.Close
import Proofs.Sol_GlobalTheory_ZetaFractionalIntegral_integrableOn_cpow_neg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ZetaFractionalIntegral
open MeasureTheory Set Filter Asymptotics

theorem GlobalTheory.ZetaFractionalIntegral.integrableOn_cpow_neg {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Set.Ioi 1) := by p2m_close @P2MRelease.sol_GlobalTheory_ZetaFractionalIntegral_integrableOn_cpow_neg
