/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiClaim145Sourc_53c6a420d106`, Prove2Me definition de9055da-b058-52b2-83e0-a72f41ee96e0
  https://prove2.me/api/v1/definitions/de9055da-b058-52b2-83e0-a72f41ee96e0
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 07:37 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 07:37 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiCaseIISourceSigmaDecay
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiClaim145CaseAssembly
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144ActualRecurrence
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144ErrorObjects
import Definitions.Def_TPB_MathlibNt_SieveTheory_Switching_SuzukiPrimeSums
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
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
open scoped Classical BigOperators
namespace MathlibNt.SieveTheory
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 1200000
/-- Claim 14.5 for the actual discrete parity sum and the literal natural
ceiling cutoff attached to the coordinate `s`. -/
def ActualClaim145BoundAt
    (S : BoundingSieve) (H : Section13HatLayers)
    (N D : ℕ) (d Δ K s C145 : ℝ) : Prop :=
  suzukiActualT S N D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
    C145 * claim14_5Scale S H N (D : ℝ) d Δ
      (sourceSigma (D : ℝ) d) K s
/-- The bounded-`K` piece suppressed by the paper's implicit-constant notation.
The constant is chosen before `K,N,D,s`; hence this is genuinely uniform on
`2 ≤ K ≤ K0`, rather than a pointwise compactness assertion. -/
def Claim145CaseABoundedKClosed
    (S : BoundingSieve) (H : Section13HatLayers)
    (d Δ C1 Θ K0 CA : ℝ) : Prop :=
  ∀ (K : ℝ) (N D : ℕ) (s : ℝ),
    2 ≤ K → K ≤ K0 → HasDimensionOneLocalProductBound S K →
    2 ≤ D → 2 ≤ s → Real.log (D : ℝ) ≤ C1 * K ^ Θ →
    ActualClaim145BoundAt S H N D d Δ K s CA
/-- Large-`K`, low-coordinate half of source Case A.  This contract is closed
only when it returns the final actual bound, not merely the frozen big-O scalar
target from `C2Claim145CaseALowS`. -/
def Claim145CaseALargeKLowSClosed
    (S : BoundingSieve) (H : Section13HatLayers)
    (d Δ C1 Θ K0 CA : ℝ) : Prop :=
  ∀ (K : ℝ) (N D : ℕ) (s : ℝ),
    K0 ≤ K → HasDimensionOneLocalProductBound S K →
    2 ≤ D → 2 ≤ s → s ≤ Real.sqrt K / Real.log K →
    Real.log (D : ℝ) ≤ C1 * K ^ Θ →
    ActualClaim145BoundAt S H N D d Δ K s CA
/-- Large-`K`, high-coordinate half of source Case A.  The logarithmic-gain
lemmas are upstream ingredients; this contract demands their completed
composition with Lemma 14.3 and Proposition 13.1(ii). -/
def Claim145CaseALargeKHighSClosed
    (S : BoundingSieve) (H : Section13HatLayers)
    (d Δ C1 Θ K0 CA : ℝ) : Prop :=
  ∀ (K : ℝ) (N D : ℕ) (s : ℝ),
    K0 ≤ K → HasDimensionOneLocalProductBound S K →
    2 ≤ D → 2 ≤ s → Real.sqrt K / Real.log K ≤ s →
    Real.log (D : ℝ) ≤ C1 * K ^ Θ →
    ActualClaim145BoundAt S H N D d Δ K s CA
/-- Source Case B.  `CB` and `C1min` are fixed before `C1`; this makes the paper's
assertion that the Case-B implicit constant is independent of `C1` visible in
the quantifier order.  `C1min ≤ C1` records that the source first chooses `C1`
sufficiently large. -/
def Claim145CaseBClosed
    (S : BoundingSieve) (H : Section13HatLayers)
    (d Δ Θ C1min CB : ℝ) : Prop :=
  ∀ (C1 K : ℝ) (N D : ℕ) (s : ℝ),
    C1min ≤ C1 → 2 ≤ K → HasDimensionOneLocalProductBound S K →
    2 ≤ D → 2 ≤ s → C1 * K ^ Θ < Real.log (D : ℝ) →
    sourceSigma (D : ℝ) d ≤ s →
    ActualClaim145BoundAt S H N D d Δ K s CB
end MathlibNt.SieveTheory
end
