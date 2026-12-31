/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiSourceRoundedGeometryPacket`, Prove2Me definition da7f88ba-56c3-5216-89d1-74b74b6b7eab
  https://prove2.me/api/v1/definitions/da7f88ba-56c3-5216-89d1-74b74b6b7eab
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 07:35 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 07:35 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiCaseIISourceSigmaDecay
import Definitions.Def_TPB_MathlibNt_SieveTheory_Switching_SuzukiPrimeSums
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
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

section
open scoped Classical BigOperators Interval
open Finset MeasureTheory Set
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 800000
/-- Every size and cutoff-geometry premise used by the double-rounded Case-II
endpoint, after substituting Suzuki's moving source cutoff.  The extra fields
`hyceil`, `hyrzr`, and `hzr2` make explicit the three immediate geometric facts
that consumers otherwise have to reconstruct from the displayed premises. -/
structure SourceRoundedGeometryPacket
    (S : BoundingSieve) (D y z : ℕ) (d s : ℝ) : Prop where
  h3σ : 3 ≤ sourceSigma (D : ℝ) d
  hD : Real.exp 1 ≤ (D : ℝ)
  hDlarge : 2 * Real.log 2 ≤ Real.log (D : ℝ)
  hwy : (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) ≤
    (D : ℝ) ^ (1 / (3 : ℝ))
  hy2 : 2 ≤ (y : ℝ)
  hyr2 : 2 ≤ (D : ℝ) ^ (1 / (3 : ℝ))
  hw2 : 2 ≤ (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d)
  hycube : ∀ p ∈ suzukiSupportedBelow S y, p ^ 3 < D
  hyceil : y = ⌈(D : ℝ) ^ (1 / (3 : ℝ))⌉₊
  hyrzr : (D : ℝ) ^ (1 / (3 : ℝ)) ≤ (D : ℝ) ^ (1 / s)
  hyz : y ≤ z
  hyLower : (y - 1) ^ 3 < D
  hyUpper : D ≤ y ^ 3
  hyDhalf : (y : ℝ) ≤ (D : ℝ) / 2
  hzceil : z = ⌈(D : ℝ) ^ (1 / s)⌉₊
  hzr2 : 2 ≤ (D : ℝ) ^ (1 / s)
  h3dlog : (3 : ℝ) ^ d ≤ Real.log (D : ℝ)
end MathlibNt.SieveTheory
end
