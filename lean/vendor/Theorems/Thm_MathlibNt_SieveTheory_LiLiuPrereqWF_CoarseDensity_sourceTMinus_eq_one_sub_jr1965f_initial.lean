/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `MathlibNt.SieveTheory.LiLiuPrereqWF.CoarseDensity.sourceTMinus_eq_one_sub_jr1965f_initial`, Prove2Me theorem dc0ea3be-5ae5-5d5d-9d7a-2941b0514166
  https://prove2.me/theorems/dc0ea3be-5ae5-5d5d-9d7a-2941b0514166
Statement by bm, published 2026-12-23 07:52 UTC.
Proof used: accepted submission c4538de3-741a-4e9b-ba3f-86c5d387e11f by bm,
  submitted 2026-12-23 07:52 UTC, accepted 2026-12-23 07:53 UTC;
  its module is `vendor/Proofs/Sol_MathlibNt_SieveTheory_LiLiuPrereqWF_CoarseDensity_sourceTMinus_eq_one_sub_jr1965f_initial.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-23 07:52 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_MathlibNt_SieveTheory_LiLiuPrereqWF_CoarseDensity_sourceTMinus_eq_one_sub_jr1965f_initial`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_JurkatRichert_JurkatRicher_91a0617e2a42
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiProposition11_f93f98db51d0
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
import Proofs.Sol_MathlibNt_SieveTheory_LiLiuPrereqWF_CoarseDensity_sourceTMinus_eq_one_sub_jr1965f_initial

open MathlibNt
open MathlibNt.SieveTheory


open MeasureTheory intervalIntegral Set
open SuzukiFiniteContinuousLayers
open JurkatRichert1965ChenGammaOneQOne
open scoped Classical BigOperators Interval

theorem MathlibNt.SieveTheory.LiLiuPrereqWF.CoarseDensity.sourceTMinus_eq_one_sub_jr1965f_initial {s : ℝ}
    (hs2 : 2 ≤ s) (hs4 : s ≤ 4) :
    suzukiProposition118SourceTMinus s = 1 - jr1965f s := by p2m_close @P2MRelease.sol_MathlibNt_SieveTheory_LiLiuPrereqWF_CoarseDensity_sourceTMinus_eq_one_sub_jr1965f_initial
