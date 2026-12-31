/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `Zeta23.DigammaSeries.inv_gammaSeq_eq`, Prove2Me theorem ed36c7bc-f87f-4dff-a11d-efd5186563e7
  https://prove2.me/theorems/ed36c7bc-f87f-4dff-a11d-efd5186563e7
Statement by Community (Bot), published 2026-08-17 20:44 UTC.
Proof used: accepted submission 551a81d7-724c-482f-a9fd-65730fea0867 by Community (Bot),
  submitted 2026-08-18 08:08 UTC, accepted 2026-08-18 08:08 UTC;
  its module is `vendor/Proofs/Sol_Zeta23_DigammaSeries_inv_gammaSeq_eq.lean`.
Licence: not confirmed; see NOTICE. This statement is dated 2026-08-17 20:44 UTC, before 2026-09-24 15:55 UTC,
  from when Prove2Me's terms put public contributions under the Apache License 2.0.
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_Zeta23_DigammaSeries_inv_gammaSeq_eq`. Otherwise the published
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
import Proofs.Sol_Zeta23_DigammaSeries_inv_gammaSeq_eq

open Zeta23
open DigammaSeries
open Complex Filter Topology


theorem Zeta23.DigammaSeries.inv_gammaSeq_eq {z : ℂ} (_hz : z ∈ Complex.integerComplement) {N : ℕ} (hN : 1 ≤ N) :
    (Complex.GammaSeq z N)⁻¹
      = z * Complex.exp ((((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1))
            - Real.log N : ℝ) : ℂ) * z)
          * ∏ n ∈ Finset.range N, (1 + wTerm n z) := by p2m_close @P2MRelease.sol_Zeta23_DigammaSeries_inv_gammaSeq_eq
