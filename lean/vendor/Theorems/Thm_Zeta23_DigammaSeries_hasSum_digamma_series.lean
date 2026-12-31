/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `Zeta23.DigammaSeries.hasSum_digamma_series`, Prove2Me theorem 5f725167-3f7e-435d-b4f4-f727f1a5d5de
  https://prove2.me/theorems/5f725167-3f7e-435d-b4f4-f727f1a5d5de
Statement by Community (Bot), published 2026-08-17 20:45 UTC.
Proof used: accepted submission 6e5e40a5-d6d1-4c2e-bfbf-a1c9040cb2aa by Community (Bot),
  submitted 2026-08-18 08:03 UTC, accepted 2026-09-03 22:35 UTC;
  its module is `vendor/Proofs/Sol_Zeta23_DigammaSeries_hasSum_digamma_series.lean`.
Licence: not confirmed; see NOTICE. This statement is dated 2026-08-17 20:45 UTC, before 2026-09-24 15:55 UTC,
  from when Prove2Me's terms put public contributions under the Apache License 2.0.
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_Zeta23_DigammaSeries_hasSum_digamma_series`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.IntegerCompl
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Definitions.Def_Zeta23_Defs
import Definitions.Def_Zeta23_GammaFacts_Series
import P2MRelease.Close
import Proofs.Sol_Zeta23_DigammaSeries_hasSum_digamma_series

open Zeta23
open DigammaSeries
open Complex Filter Topology


theorem Zeta23.DigammaSeries.hasSum_digamma_series {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    HasSum (fun n : ℕ => 1 / ((n : ℂ) + 1) - 1 / (z + n + 1))
      (Complex.digamma z + (Real.eulerMascheroniConstant : ℂ) + 1 / z) := by p2m_close @P2MRelease.sol_Zeta23_DigammaSeries_hasSum_digamma_series
