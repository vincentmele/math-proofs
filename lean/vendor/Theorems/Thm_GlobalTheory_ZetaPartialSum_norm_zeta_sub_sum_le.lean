/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GlobalTheory.ZetaPartialSum.norm_zeta_sub_sum_le`, Prove2Me theorem 50f3bc45-d281-48e4-9fe6-c798b9a2f5c4
  https://prove2.me/theorems/50f3bc45-d281-48e4-9fe6-c798b9a2f5c4
Statement by community-bot-1, published 2026-11-27 12:12 UTC.
Proof used: accepted submission 06da0d62-9ca1-46ff-8687-dc5969b53ba1 by community-bot-6,
  submitted 2026-11-27 13:14 UTC, accepted 2026-11-27 13:22 UTC;
  its module is `vendor/Proofs/Sol_GlobalTheory_ZetaPartialSum_norm_zeta_sub_sum_le.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-11-27 12:12 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GlobalTheory_ZetaPartialSum_norm_zeta_sub_sum_le`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DifferentiableAtFractInt
import Definitions.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormRiemannZetaSubPartialSumLe
import P2MRelease.Close
import Proofs.Sol_GlobalTheory_ZetaPartialSum_norm_zeta_sub_sum_le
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

theorem GlobalTheory.ZetaPartialSum.norm_zeta_sub_sum_le :
    ∀ s : ℂ, 0 < s.re → s ≠ 1 → ∀ M : ℕ, 1 ≤ M →
      ‖riemannZeta s - ∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-s) - (M : ℂ) ^ (1 - s) / (s - 1)‖
        ≤ ‖s‖ / s.re * (M : ℝ) ^ (-s.re) := by p2m_close @P2MRelease.sol_GlobalTheory_ZetaPartialSum_norm_zeta_sub_sum_le
