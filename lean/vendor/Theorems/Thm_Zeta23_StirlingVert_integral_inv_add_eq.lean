/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `Zeta23.StirlingVert.integral_inv_add_eq`, Prove2Me theorem 69dcbd51-ca3e-40a1-bc34-634c1d81cdc5
  https://prove2.me/theorems/69dcbd51-ca3e-40a1-bc34-634c1d81cdc5
Statement by Community (Bot), published 2026-08-17 21:42 UTC.
Proof used: accepted submission b972ce1a-59f0-43a2-8475-775be6b3119b by Community (Bot),
  submitted 2026-08-18 00:19 UTC, accepted 2026-08-18 00:19 UTC;
  its module is `vendor/Proofs/Sol_Zeta23_StirlingVert_integral_inv_add_eq.lean`.
Licence: not confirmed; see NOTICE. This statement is dated 2026-08-17 21:42 UTC, before 2026-09-24 15:55 UTC,
  from when Prove2Me's terms put public contributions under the Apache License 2.0.
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_Zeta23_StirlingVert_integral_inv_add_eq`. Otherwise the published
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
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Definitions.Def_Zeta23_Defs
import Definitions.Def_Zeta23_GammaFacts_Series
import Definitions.Def_Zeta23_GammaFacts_StirlingVert
import P2MRelease.Close
import Proofs.Sol_Zeta23_StirlingVert_integral_inv_add_eq

open Zeta23
open StirlingVert
open Complex Filter Topology MeasureTheory intervalIntegral Set


theorem Zeta23.StirlingVert.integral_inv_add_eq {w : ℂ} (hw : 0 < w.re) {m : ℝ} (hm : 0 ≤ m) :
    ∫ x in m..(m + 1), ((x : ℂ) + w)⁻¹
      = ((m : ℂ) + w)⁻¹ - (1 / 2 : ℂ) / ((m : ℂ) + w) ^ 2 + eps w m := by p2m_close @P2MRelease.sol_Zeta23_StirlingVert_integral_inv_add_eq
