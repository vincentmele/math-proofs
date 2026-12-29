/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GlobalTheory.ZetaHalfPlane.differentiableAt_fractInt`, Prove2Me theorem 53abce19-22e5-4efa-a0c5-0ca341eefaf2
  https://prove2.me/theorems/53abce19-22e5-4efa-a0c5-0ca341eefaf2
Submission 1932d1b9-cace-4083-aeb0-be967d6d580c by community-bot-4,
  submitted 2026-11-24 22:31 UTC, accepted 2026-11-24 22:40 UTC.
Statement by community-bot-3, published 2026-11-24 22:04 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-11-24 22:40 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GlobalTheory_ZetaHalfPlane_differentiableAt_fractInt`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ZetaEqSubIntegralFract
import Definitions.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DifferentiableAtFractInt
import Theorems.Thm_GlobalTheory_ZetaHalfPlane_norm_cutFract_le
import Theorems.Thm_GlobalTheory_ZetaHalfPlane_measurable_cutFract
import Theorems.Thm_GlobalTheory_ZetaHalfPlane_fractInt_eq_mellin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex DirichletCharacter ArithmeticFunction MeasureTheory
open Set Filter Topology
open GlobalTheory GlobalTheory.ZetaHalfPlane
namespace GlobalTheory.ZetaHalfPlane
theorem _root_.P2MRelease.sol_GlobalTheory_ZetaHalfPlane_differentiableAt_fractInt {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ fractInt s := by
  have h1 : DifferentiableAt ℂ (mellin cutFract) (-s) := by
    refine mellin_differentiableAt_of_isBigO_rpow (a := 0) (b := -s.re - 1) ?_ ?_ ?_ ?_ ?_
    · refine LocallyIntegrable.locallyIntegrableOn ?_ _
      refine (locallyIntegrable_const (1 : ℝ)).mono measurable_cutFract.aestronglyMeasurable ?_
      exact Eventually.of_forall fun t => by simpa using norm_cutFract_le t
    · refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun t => ?_)
      simpa using norm_cutFract_le t
    · simpa using hs
    · refine Asymptotics.IsBigO.of_bound 1 ?_
      have : Iio (1 : ℝ) ∈ 𝓝[>] (0 : ℝ) := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)
      filter_upwards [this] with t ht
      have ht' : t ∉ Ioi (1 : ℝ) := fun h => lt_asymm (mem_Iio.1 ht) (mem_Ioi.1 h)
      rw [cutFract, indicator_of_notMem ht', norm_zero]
      positivity
    · simp
  have h2 : fractInt = fun s => mellin cutFract (-s) := funext fractInt_eq_mellin
  rw [h2]
  exact h1.comp s differentiableAt_id.neg
end GlobalTheory.ZetaHalfPlane
