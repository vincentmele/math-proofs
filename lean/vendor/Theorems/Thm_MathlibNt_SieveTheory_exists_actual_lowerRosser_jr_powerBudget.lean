/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `MathlibNt.SieveTheory.exists_actual_lowerRosser_jr_powerBudget`, Prove2Me theorem f8f7f93e-3964-5727-abb8-c6b5c1d6bb5a
  https://prove2.me/theorems/f8f7f93e-3964-5727-abb8-c6b5c1d6bb5a
Statement by bm, published 2026-12-23 07:56 UTC.
Proof used: accepted submission 9eca0f31-e148-49ff-ae6c-2994d0bc5804 by bm,
  submitted 2026-12-23 07:56 UTC, accepted 2026-12-23 07:57 UTC;
  its module is `vendor/Proofs/Sol_MathlibNt_SieveTheory_exists_actual_lowerRosser_jr_powerBudget.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-23 07:56 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_MathlibNt_SieveTheory_exists_actual_lowerRosser_jr_powerBudget`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Definitions.Def_TPB_AnalyticNumberTheory_Sieve_LinearSieve
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_FiniteWeights
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_JurkatRichert_JurkatRicher_91a0617e2a42
import Definitions.Def_TPB_MathlibNt_SieveTheory_Switching_SuzukiPrimeSums
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Finset.Interval
import Mathlib.Data.List.Induction
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.AlmostPrime
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.ProjIcc
import P2MRelease.Close
import Proofs.Sol_MathlibNt_SieveTheory_exists_actual_lowerRosser_jr_powerBudget

set_option autoImplicit false
set_option warningAsError false
open MathlibNt
open MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple

open JurkatRichert1965ChenGammaOneQOne

theorem MathlibNt.SieveTheory.exists_actual_lowerRosser_jr_powerBudget :
    ∃ A : ℝ, 0 < A ∧ ∀ (S : BoundingSieve) (K : ℝ),
      2 ≤ K → HasDimensionOneLocalProductBound S K →
      ∀ (D : ℕ) (z : ℝ), 2 ≤ D → 1 < z →
      (∀ p ∈ S.prodPrimes.primeFactors, (p : ℝ) < z) →
      let t := Real.log (D : ℝ) / Real.log z
      2 ≤ t → t ^ 13 ≤ Real.log (D : ℝ) →
      Real.exp 1 ≤ Real.log (D : ℝ) →
      AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S *
        (jr1965f t - A * Real.exp (Real.sqrt K) *
          (Real.log (D : ℝ)) ^ (-(1 / 3 : ℝ))) ≤
      S.mainSum (lowerRosserWeight S.prodPrimes D) := by p2m_close @P2MRelease.sol_MathlibNt_SieveTheory_exists_actual_lowerRosser_jr_powerBudget
