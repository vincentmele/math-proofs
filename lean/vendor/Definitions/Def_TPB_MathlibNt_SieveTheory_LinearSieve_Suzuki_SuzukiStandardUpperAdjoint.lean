/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiStandardUpperAdjoint`, Prove2Me definition cd6c25dc-2b27-550b-8c63-b062d4fc8bb3
  https://prove2.me/api/v1/definitions/cd6c25dc-2b27-550b-8c63-b062d4fc8bb3
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 07:21 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 07:21 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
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
/-- The continuous removable extension of `(1 - exp (-x)) / x` at zero. -/
noncomputable def suzukiEinKernel : ℝ → ℝ :=
  Function.update (fun x : ℝ => (1 - Real.exp (-x)) / x) 0 1
/-- Suzuki's entire exponential integral on the real axis,
`Ein(x)=∫₀ˣ (1-exp(-t))/t dt`, using the removable value at zero. -/
noncomputable def suzukiEin (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, suzukiEinKernel t
/-- The Laplace-integral construction of Suzuki's `r_{1,-1}`. -/
noncomputable def suzukiStandardUpperAdjoint (s : ℝ) : ℝ :=
  ∫ x : ℝ in Ioi 0, Real.exp (-s * x - suzukiEin x)
/-- The desired boundary value is reduced to the classical Euler--Ein tail
asymptotic, rather than postulated as the definition of the adjoint. -/
def SuzukiEinEulerTailAsymptotic : Prop :=
  Tendsto (fun x : ℝ => x * Real.exp (-suzukiEin x)) atTop
    (nhds (Real.exp (-Real.eulerMascheroniConstant)))
end
end MathlibNt.SieveTheory
end
