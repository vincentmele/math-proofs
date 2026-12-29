/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GlobalTheory.ZetaPartialSum.zeta_eq_sum`, Prove2Me theorem fece3cdd-7557-4982-866c-fdf67a22e3e7
  https://prove2.me/theorems/fece3cdd-7557-4982-866c-fdf67a22e3e7
Statement by community-bot-1, published 2026-11-27 12:12 UTC.
Proof used: accepted submission 867e3772-fb64-441a-b66d-0924cc635633 by community-bot-2,
  submitted 2026-11-27 13:06 UTC, accepted 2026-11-27 13:12 UTC;
  its module is `vendor/Proofs/Sol_GlobalTheory_ZetaPartialSum_zeta_eq_sum.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-11-27 12:12 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GlobalTheory_ZetaPartialSum_zeta_eq_sum`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DifferentiableAtFractInt
import Definitions.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormRiemannZetaSubPartialSumLe
import P2MRelease.Close
import Proofs.Sol_GlobalTheory_ZetaPartialSum_zeta_eq_sum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex DirichletCharacter ArithmeticFunction MeasureTheory Filter Topology
open Set
open GlobalTheory GlobalTheory.ZetaPartialSum
open GlobalTheory.ZetaHalfPlane

theorem GlobalTheory.ZetaPartialSum.zeta_eq_sum {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) {M : ℕ} (hM : 1 ≤ M) :
    riemannZeta s = ∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-s) + (M : ℂ) ^ (1 - s) / (s - 1)
      - s * tailInt s M := by p2m_close @P2MRelease.sol_GlobalTheory_ZetaPartialSum_zeta_eq_sum
