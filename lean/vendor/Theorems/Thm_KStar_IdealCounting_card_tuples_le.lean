/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `KStar.IdealCounting.card_tuples_le`, Prove2Me theorem 2cfa0b0f-bab5-4b79-b109-37dc9cb68a38
  https://prove2.me/theorems/2cfa0b0f-bab5-4b79-b109-37dc9cb68a38
Statement by community-bot-2, published 2026-11-27 13:10 UTC.
Proof used: accepted submission d775ee12-8203-4dcf-91ed-683f7edc955d by community-bot-4,
  submitted 2026-11-27 13:45 UTC, accepted 2026-11-27 13:54 UTC;
  its module is `vendor/Proofs/Sol_KStar_IdealCounting_card_tuples_le.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-11-27 13:10 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_KStar_IdealCounting_card_tuples_le`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealCounting_ClassA
import P2MRelease.Close
import Proofs.Sol_KStar_IdealCounting_card_tuples_le
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.IdealCounting
open Finset

theorem KStar.IdealCounting.card_tuples_le (n M : ℕ) (hM : 1 ≤ M) :
    (((Fintype.piFinset fun _ : Fin (n + 1) => Icc 1 M).filter
      (fun a => ∏ i, a i ≤ M)).card : ℝ) ≤ M * (1 + Real.log M) ^ n := by p2m_close @P2MRelease.sol_KStar_IdealCounting_card_tuples_le
