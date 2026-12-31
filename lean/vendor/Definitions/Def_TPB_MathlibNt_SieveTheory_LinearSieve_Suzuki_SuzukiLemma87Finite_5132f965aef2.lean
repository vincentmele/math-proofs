/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma87Finite_5132f965aef2`, Prove2Me definition 334e8910-bbb5-59bf-83f0-8b63d127a9f6
  https://prove2.me/api/v1/definitions/334e8910-bbb5-59bf-83f0-8b63d127a9f6
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 07:35 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 07:35 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiFiniteContinuousLayers
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiFiniteSourceLayerLemma86
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Interval
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Tactic

section
open scoped Classical BigOperators
open MeasureTheory Set
namespace MathlibNt.SieveTheory.SwitchingPrinciple
open SuzukiFiniteContinuousLayers
set_option maxHeartbeats 800000
/-- Global continuous extension of `t ↦ T_M(t-1)`, clamped at the left
source coordinate `τ-1`. -/
noncomputable def finiteSourceLayerShiftClamp
    (β : ℝ) (M : ℕ) (τ : ℝ) (t : ℝ) : ℝ :=
  finiteSourceLayerOneClamp β M (τ - 1) (t - 1)
/-- Source indices whose `(9.2)` predecessors comprise `T_{N-1}`. -/
def finiteSourceRecursionIndices (N : ℕ) : Finset ℕ :=
  (Finset.Icc 2 N).filter (fun n => n % 2 = N % 2)
/-- The sum of the normalized predecessor integrands appearing in `(9.2)` for
all source indices selected by `T_N`. -/
noncomputable def finiteSourceRecursionIntegrand
    (β : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  ∑ n ∈ finiteSourceRecursionIndices N, suzukiLayer 1 β (n - 1) (t - 1)
end MathlibNt.SieveTheory.SwitchingPrinciple
end
