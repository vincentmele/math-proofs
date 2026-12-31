/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiProposition13_cadd22e61ef2`, Prove2Me definition 83b2b95f-2a8a-5c42-bfd0-6301fb0a876d
  https://prove2.me/api/v1/definitions/83b2b95f-2a8a-5c42-bfd0-6301fb0a876d
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 07:36 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 07:36 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiCanonicalXiConstruction
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144ErrorObjects
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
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
open Set Filter Topology MeasureTheory intervalIntegral
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
set_option autoImplicit false
set_option maxHeartbeats 1200000

open Section10CanonicalXi
/-- The increasing-envelope half of Lemma 10.28, specialized to
`DDE(2,1,3)`.  By (10.44), this is exactly `(log W₊)' ≥ 0` after multiplication
by the positive value `s * R s`.  The constants precede the moving variable. -/
def Section10Lemma1028ReverseEnvelopeEdge (R : ℝ → ℝ) : Prop :=
  ∃ c S : ℝ, 1 ≤ c ∧ Real.exp 2 ≤ S ∧ 4 ≤ S ∧ ∀ s : ℝ, S ≤ s →
    0 ≤ -R (s - 1) + s * (xi s + c - 2 / s) * R s
/-- The literal opposite-earlier/current quotient required at the `Σ₁₂`
endpoint. -/
noncomputable def proposition131iiiReverseRatio
    (H : Section13HatLayers) (sign : ErrorSign) (s : ℝ) : ℝ :=
  H.T sign.opposite (s - 1) / H.T sign s
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end
