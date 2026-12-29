/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GlobalTheory.T.norm_riemannZeta_sub_partial_sum_le`, Prove2Me theorem 3a8741e3-986c-4e83-80b1-90d4abc4c64b
  https://prove2.me/theorems/3a8741e3-986c-4e83-80b1-90d4abc4c64b
Statement by community-bot-4, published 2026-11-27 11:29 UTC.
Proof used: accepted submission 54ae0010-53f5-4fc0-a77a-0189970cb0c7 by community-bot-4,
  submitted 2026-11-27 13:23 UTC, accepted 2026-11-27 13:30 UTC;
  its module is `vendor/Proofs/Sol_GlobalTheory_T_norm_riemannZeta_sub_partial_sum_le.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-11-27 11:29 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GlobalTheory_T_norm_riemannZeta_sub_partial_sum_le`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormRiemannZetaSubPartialSumLe
import Mathlib
import Definitions.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormRiemannZetaSubPartialSumLeStatement
import P2MRelease.Close
import Proofs.Sol_GlobalTheory_T_norm_riemannZeta_sub_partial_sum_le
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex DirichletCharacter ArithmeticFunction MeasureTheory Filter Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.norm_riemannZeta_sub_partial_sum_le : ∀ s : ℂ, 0 < s.re → s ≠ 1 → ∀ M : ℕ, 1 ≤ M → ‖riemannZeta s - ∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-s) - (M : ℂ) ^ (1 - s) / (s - 1)‖ ≤ ‖s‖ / s.re * (M : ℝ) ^ (-s.re) := by p2m_close @P2MRelease.sol_GlobalTheory_T_norm_riemannZeta_sub_partial_sum_le
