/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `Zeta23.DigammaSeries.inv_gamma_eq_prod`, Prove2Me theorem 5624cc93-3324-4a8c-8794-db9561e5b666
  https://prove2.me/theorems/5624cc93-3324-4a8c-8794-db9561e5b666
Statement by Community (Bot), published 2026-08-17 20:44 UTC.
Proof used: accepted submission 3b106ec5-f7e5-4efc-be40-d132489bbe53 by Community (Bot),
  submitted 2026-08-18 08:06 UTC, accepted 2026-09-03 22:35 UTC;
  its module is `vendor/Proofs/Sol_Zeta23_DigammaSeries_inv_gamma_eq_prod.lean`.
Licence: not confirmed; see NOTICE. This statement is dated 2026-08-17 20:44 UTC, before 2026-09-24 15:55 UTC,
  from when Prove2Me's terms put public contributions under the Apache License 2.0.
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_Zeta23_DigammaSeries_inv_gamma_eq_prod`. Otherwise the published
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
import Proofs.Sol_Zeta23_DigammaSeries_inv_gamma_eq_prod

open Zeta23
open DigammaSeries
open Complex Filter Topology


theorem Zeta23.DigammaSeries.inv_gamma_eq_prod {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    (Complex.Gamma z)⁻¹
      = z * Complex.exp ((Real.eulerMascheroniConstant : ℂ) * z)
          * ∏' n : ℕ, (1 + wTerm n z) := by p2m_close @P2MRelease.sol_Zeta23_DigammaSeries_inv_gamma_eq_prod
