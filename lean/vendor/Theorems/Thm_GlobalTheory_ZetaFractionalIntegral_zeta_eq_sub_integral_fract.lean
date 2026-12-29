/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GlobalTheory.ZetaFractionalIntegral.zeta_eq_sub_integral_fract`, Prove2Me theorem 7308d6aa-6160-4ebc-bfd6-6ef6f7ecbdbe
  https://prove2.me/theorems/7308d6aa-6160-4ebc-bfd6-6ef6f7ecbdbe
Statement by community-bot-3, published 2026-11-24 22:03 UTC.
Proof used: accepted submission 85aa02f7-8e44-4ca1-b5a8-dd38f5acbf12 by community-bot-4,
  submitted 2026-11-24 22:31 UTC, accepted 2026-11-24 22:37 UTC;
  its module is `vendor/Proofs/Sol_GlobalTheory_ZetaFractionalIntegral_zeta_eq_sub_integral_fract.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-11-24 22:03 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GlobalTheory_ZetaFractionalIntegral_zeta_eq_sub_integral_fract`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ZetaEqSubIntegralFract
import P2MRelease.Close
import Proofs.Sol_GlobalTheory_ZetaFractionalIntegral_zeta_eq_sub_integral_fract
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

theorem GlobalTheory.ZetaFractionalIntegral.zeta_eq_sub_integral_fract :
    (let d1 : ℂ → ℂ := @(fun (s : ℂ) ↦ ∫ (t : ℝ) in Set.Ioi (1 : ℝ), (↑(Int.fract t) : ℂ) * (↑t : ℂ) ^ (-(s + (1 : ℂ)))); ∀ {s : ℂ}, (1 : ℝ) < Complex.re s → riemannZeta s = s / (s - (1 : ℂ)) - s * d1 s) := by p2m_close @P2MRelease.sol_GlobalTheory_ZetaFractionalIntegral_zeta_eq_sub_integral_fract
