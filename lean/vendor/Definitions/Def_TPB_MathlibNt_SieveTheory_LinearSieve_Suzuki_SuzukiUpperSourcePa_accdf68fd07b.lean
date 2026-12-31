/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiUpperSourcePa_accdf68fd07b`, Prove2Me definition aec4dadc-b6e9-5008-9df1-095d39ee4a5b
  https://prove2.me/api/v1/definitions/aec4dadc-b6e9-5008-9df1-095d39ee4a5b
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 07:30 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 07:30 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiStandardUpperAdjoint
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiUpperSourcePa_e777df89a38b
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.AlmostPrime
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Order.ProjIcc

section
namespace MathlibNt.SieveTheory
open Filter Topology MeasureTheory intervalIntegral Set
open scoped Interval
noncomputable section
/-- Exact forward integral DDE required of the already-defined genuine upper
source.  This is an independently producible source-series theorem. -/
def SuzukiUpperSourcePIntegralDDE : Prop :=
  ContinuousOn suzukiUpperSourceP (Ici (1 : ℝ)) ∧
    ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      b * suzukiUpperSourceP b - a * suzukiUpperSourceP a =
        ∫ t in a..b, suzukiUpperSourceP (t - 1)
/-- Exact, independent tail target for the genuine upper source. -/
def SuzukiUpperSourcePTail : Prop :=
  Tendsto suzukiUpperSourceP atTop (nhds 2)
/-- The differential identity required from the Laplace-integral standard
adjoint.  It does not include any pairing normalization. -/
def SuzukiStandardUpperAdjointDDE : Prop :=
  ∀ s : ℝ, 2 ≤ s →
    HasDerivAt suzukiStandardUpperAdjoint
      (-suzukiStandardUpperAdjoint (s + 1) / s) s
/-- The residual moving-window estimate.  It is isolated from both the source
DDE and Proposition 11.8; analytically it follows from the two pointwise tails
and local continuity. -/
def SuzukiUpperSourcePairingWindowTail : Prop :=
  Tendsto (fun s : ℝ =>
    ∫ t in (s - 1)..s,
      suzukiStandardUpperAdjoint (t + 1) * suzukiUpperSourceP t)
    atTop (nhds 0)
/-- The same pairing formula with the source exposed as an argument. -/
noncomputable def upperSourcePairingFor (P p : ℝ → ℝ) (s : ℝ) : ℝ :=
  s * p s * P s + ∫ t in (s - 1)..s, p (t + 1) * P t
end
end MathlibNt.SieveTheory
end
