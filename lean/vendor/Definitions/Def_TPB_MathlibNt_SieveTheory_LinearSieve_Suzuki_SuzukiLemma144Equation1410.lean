/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144Equation1410`, Prove2Me definition 48dbfef0-87dc-5917-90ca-b933b6f79dfb
  https://prove2.me/api/v1/definitions/48dbfef0-87dc-5917-90ca-b933b6f79dfb
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 07:35 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 07:35 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiFiniteContinuousLayers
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
open scoped Classical BigOperators
open Finset
namespace MathlibNt.SieveTheory.SwitchingPrinciple
namespace SuzukiLemma144Equation1410
open SuzukiFiniteContinuousLayers

/-- The finite prime carrier in the range
`D^(1/σ) ≤ p < D^(1/τ)`.  The casts make the real-power cutoffs explicit. -/
noncomputable def sigmaOneCarrier
    (support : Finset ℕ) (D : ℕ) (σ τ : ℝ) : Finset ℕ :=
  support.filter fun p =>
    (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) ∧ (p : ℝ) < (D : ℝ) ^ (1 / τ)
/-- The continuous coordinate at the inherited depth in (14.10). -/
noncomputable def inheritedCoordinate (D p : ℕ) : ℝ :=
  Real.log (D : ℝ) / Real.log (p : ℝ) - 1
/-- The coordinate obtained by applying the induction theorem literally at the
natural recursive argument `D ⌈/⌉ p`. -/
noncomputable def recursiveCoordinate (D p : ℕ) : ℝ :=
  Real.log ((D ⌈/⌉ p : ℕ) : ℝ) / Real.log (p : ℝ)
/-- The induction theorem applied literally at the natural recursive argument.
Unlike `PointwiseInductionContract`, this contract does not silently replace
`log ⌈D/p⌉ / log p` by `log D / log p - 1`. -/
def NaturalCeilPointwiseInductionContract
    (support : Finset ℕ) (T : ℕ → ℕ → ℕ → ℝ)
    (V : ℕ → ℝ) (E : ℕ → ℕ → ℝ → ℝ)
    (β C K Δ : ℝ) (N D : ℕ) (σ τ : ℝ) : Prop :=
  ∀ p ∈ sigmaOneCarrier support D σ τ,
    T (N - 1) (D ⌈/⌉ p) p ≤
      V p *
        (finiteSourceLayer 1 β (N - 1) (recursiveCoordinate D p) +
          C * Real.exp (Real.sqrt K) *
            E (N - 1) (D ⌈/⌉ p) (recursiveCoordinate D p) *
              (Real.log ((D ⌈/⌉ p : ℕ) : ℝ)) ^ (-Δ))
/-- Narrow pointwise induction contract used in (14.10).

The discrete recursive argument is `D ⌈/⌉ p` (natural ceiling division), while
both occurrences of the continuous coordinate are exactly
`log D / log p - 1`. -/
def PointwiseInductionContract
    (support : Finset ℕ) (T : ℕ → ℕ → ℕ → ℝ)
    (V : ℕ → ℝ) (E : ℕ → ℕ → ℝ → ℝ)
    (β C K Δ : ℝ) (N D : ℕ) (σ τ : ℝ) : Prop :=
  ∀ p ∈ sigmaOneCarrier support D σ τ,
    T (N - 1) (D ⌈/⌉ p) p ≤
      V p *
        (finiteSourceLayer 1 β (N - 1) (inheritedCoordinate D p) +
          C * Real.exp (Real.sqrt K) *
            E (N - 1) (D ⌈/⌉ p) (inheritedCoordinate D p) *
              (Real.log ((D ⌈/⌉ p : ℕ) : ℝ)) ^ (-Δ))
/-- Suzuki's `Σ₁`, restricted to the finite range in (14.10). -/
noncomputable def sigmaOne
    (support : Finset ℕ) (omega : ℕ → ℝ) (T : ℕ → ℕ → ℕ → ℝ)
    (N D : ℕ) (σ τ : ℝ) : ℝ :=
  ∑ p ∈ sigmaOneCarrier support D σ τ,
    omega p * T (N - 1) (D ⌈/⌉ p) p
/-- The main-term sum `Σ₁₁` in (14.10), with the normalization `V(p)/V(z)`
displayed rather than cancelled. -/
noncomputable def sigmaEleven
    (support : Finset ℕ) (omega V : ℕ → ℝ) (Vz β : ℝ)
    (N D : ℕ) (σ τ : ℝ) : ℝ :=
  Vz * ∑ p ∈ sigmaOneCarrier support D σ τ,
    omega p * V p / Vz *
      finiteSourceLayer 1 β (N - 1) (inheritedCoordinate D p)
/-- The inherited-error sum `Σ₁₂` in (14.10). -/
noncomputable def sigmaTwelve
    (support : Finset ℕ) (omega V : ℕ → ℝ)
    (E : ℕ → ℕ → ℝ → ℝ) (Vz C K Δ : ℝ)
    (N D : ℕ) (σ τ : ℝ) : ℝ :=
  C * Real.exp (Real.sqrt K) * Vz *
    ∑ p ∈ sigmaOneCarrier support D σ τ,
      omega p * V p / Vz *
        E (N - 1) (D ⌈/⌉ p) (inheritedCoordinate D p) *
          (Real.log ((D ⌈/⌉ p : ℕ) : ℝ)) ^ (-Δ)
end SuzukiLemma144Equation1410
end MathlibNt.SieveTheory.SwitchingPrinciple
end
