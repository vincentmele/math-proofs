/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma143UniformTailCore`, Prove2Me definition 5f9af26b-453e-528e-9d2d-abf67efc926a
  https://prove2.me/api/v1/definitions/5f9af26b-453e-528e-9d2d-abf67efc926a
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 07:36 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 07:36 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiVnSemanticResolution
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.AlmostPrime
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.InfiniteSum.Basic

section
open scoped Classical BigOperators
open Finset Set
namespace MathlibNt.SieveTheory
/-- The exponential series restricted to indices `n ≥ M`. -/
noncomputable def suzukiExponentialTail (L : ℝ) (M : ℕ) : ℝ :=
  ∑' n : ℕ, if M ≤ n then L ^ n / (n.factorial : ℝ) else 0
/-- The expected pointwise interface of Suzuki Lemma 14.1.  It is deliberately
pointwise, rather than an assumption of the desired tail estimate. -/
def SuzukiLemma141Majorant (S : BoundingSieve) (D z : ℕ) (L : ℝ) : Prop :=
  ∀ n : ℕ, suzukiSourceV S n D z ≤ L ^ n / (n.factorial : ℝ)
end MathlibNt.SieveTheory
end
