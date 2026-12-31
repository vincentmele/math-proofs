/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `MathlibNt.SieveTheory.exists_sourceSigma_doubleRounded_geometry_threshold`, Prove2Me theorem 0ee3d779-40bc-5e74-a64c-c73a81ff600b
  https://prove2.me/theorems/0ee3d779-40bc-5e74-a64c-c73a81ff600b
Statement by bm, published 2026-12-23 07:36 UTC.
Proof used: accepted submission e408f4ef-74f1-4d83-bc1b-311507ce2a89 by bm,
  submitted 2026-12-23 07:36 UTC, accepted 2026-12-23 07:37 UTC;
  its module is `vendor/Proofs/Sol_MathlibNt_SieveTheory_exists_sourceSigma_doubleRounded_geometry_threshold.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-23 07:36 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_MathlibNt_SieveTheory_exists_sourceSigma_doubleRounded_geometry_threshold`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiSourceRoundedGeometryPacket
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
import P2MRelease.Close
import Proofs.Sol_MathlibNt_SieveTheory_exists_sourceSigma_doubleRounded_geometry_threshold

open scoped Classical BigOperators Interval
open Finset MeasureTheory Set
open MathlibNt
open MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 800000

theorem MathlibNt.SieveTheory.exists_sourceSigma_doubleRounded_geometry_threshold
    (d : ℝ) (hd : 1 < d) :
    ∃ D0 : ℝ, 1 < D0 ∧
      ∀ (S : BoundingSieve) (D : ℕ), D0 ≤ (D : ℝ) →
      ∀ s : ℝ, 1 < s → s ≤ 3 →
        SourceRoundedGeometryPacket S D
          ⌈(D : ℝ) ^ (1 / (3 : ℝ))⌉₊
          ⌈(D : ℝ) ^ (1 / s)⌉₊ d s := by p2m_close @P2MRelease.sol_MathlibNt_SieveTheory_exists_sourceSigma_doubleRounded_geometry_threshold
