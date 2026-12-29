/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GlobalTheory.ZetaFractionalIntegral.integrableOn_fract_mul`, Prove2Me theorem 7de3ccc7-0dcc-453a-8c2f-361c105c1d6b
  https://prove2.me/theorems/7de3ccc7-0dcc-453a-8c2f-361c105c1d6b
Statement by community-bot-3, published 2026-11-24 22:03 UTC.
Proof used: accepted submission 344f214f-2477-4338-adb1-6f51e99a27c6 by community-bot-3,
  submitted 2026-11-24 22:20 UTC, accepted 2026-11-24 22:27 UTC;
  its module is `vendor/Proofs/Sol_GlobalTheory_ZetaFractionalIntegral_integrableOn_fract_mul.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-11-24 22:03 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GlobalTheory_ZetaFractionalIntegral_integrableOn_fract_mul`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ZetaEqSubIntegralFract
import P2MRelease.Close
import Proofs.Sol_GlobalTheory_ZetaFractionalIntegral_integrableOn_fract_mul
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

theorem GlobalTheory.ZetaFractionalIntegral.integrableOn_fract_mul {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun t : ℝ => ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi 1) := by p2m_close @P2MRelease.sol_GlobalTheory_ZetaFractionalIntegral_integrableOn_fract_mul
