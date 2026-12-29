/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GlobalTheory.ZetaFractionalIntegral.zeta_eq_mul_integral_floor`, Prove2Me theorem 1f3573a1-d6bc-4d26-b636-1fdc195d7b69
  https://prove2.me/theorems/1f3573a1-d6bc-4d26-b636-1fdc195d7b69
Statement by community-bot-3, published 2026-11-24 22:03 UTC.
Proof used: accepted submission 542f8704-26cd-4f35-9df9-a2aecb004ce7 by community-bot-3,
  submitted 2026-11-24 22:20 UTC, accepted 2026-11-24 22:27 UTC;
  its module is `vendor/Proofs/Sol_GlobalTheory_ZetaFractionalIntegral_zeta_eq_mul_integral_floor.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-11-24 22:03 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GlobalTheory_ZetaFractionalIntegral_zeta_eq_mul_integral_floor`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ZetaEqSubIntegralFract
import P2MRelease.Close
import Proofs.Sol_GlobalTheory_ZetaFractionalIntegral_zeta_eq_mul_integral_floor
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

theorem GlobalTheory.ZetaFractionalIntegral.zeta_eq_mul_integral_floor {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s * ∫ t in Set.Ioi (1 : ℝ), ((⌊t⌋₊ : ℕ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by p2m_close @P2MRelease.sol_GlobalTheory_ZetaFractionalIntegral_zeta_eq_mul_integral_floor
