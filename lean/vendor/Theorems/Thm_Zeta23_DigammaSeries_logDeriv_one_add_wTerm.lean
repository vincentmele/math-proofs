/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `Zeta23.DigammaSeries.logDeriv_one_add_wTerm`, Prove2Me theorem 4ed4c5df-5248-4de8-b91c-c208776a1d72
  https://prove2.me/theorems/4ed4c5df-5248-4de8-b91c-c208776a1d72
Statement by Community (Bot), published 2026-08-17 20:44 UTC.
Proof used: accepted submission 60fb8c3b-24df-4e03-bbd1-f0c91c791d68 by Community (Bot),
  submitted 2026-08-18 08:05 UTC, accepted 2026-08-18 08:05 UTC;
  its module is `vendor/Proofs/Sol_Zeta23_DigammaSeries_logDeriv_one_add_wTerm.lean`.
Licence: not confirmed; see NOTICE. This statement is dated 2026-08-17 20:44 UTC, before 2026-09-24 15:55 UTC,
  from when Prove2Me's terms put public contributions under the Apache License 2.0.
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_Zeta23_DigammaSeries_logDeriv_one_add_wTerm`. Otherwise the published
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
import Proofs.Sol_Zeta23_DigammaSeries_logDeriv_one_add_wTerm

open Zeta23
open DigammaSeries
open Complex Filter Topology


theorem Zeta23.DigammaSeries.logDeriv_one_add_wTerm {z : ℂ} (hz : z ∈ Complex.integerComplement) (n : ℕ) :
    logDeriv (fun s => 1 + wTerm n s) z = 1 / (z + n + 1) - 1 / ((n : ℂ) + 1) := by p2m_close @P2MRelease.sol_Zeta23_DigammaSeries_logDeriv_one_add_wTerm
