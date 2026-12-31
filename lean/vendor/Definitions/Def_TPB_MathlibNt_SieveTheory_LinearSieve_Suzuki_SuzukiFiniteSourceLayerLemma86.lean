/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiFiniteSourceLayerLemma86`, Prove2Me definition 4dea386b-905d-5260-9800-c4eb39d73c84
  https://prove2.me/api/v1/definitions/4dea386b-905d-5260-9800-c4eb39d73c84
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 07:35 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 07:35 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiFiniteContinuousLayers
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

section
namespace MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open Set
noncomputable section
/-- Global lower-clamped extension of a finite source layer. -/
noncomputable def finiteSourceLayerOneClamp
    (β : ℝ) (N : ℕ) (s : ℝ) (t : ℝ) : ℝ :=
  finiteSourceLayer 1 β N (max s t)
end
end MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
end
