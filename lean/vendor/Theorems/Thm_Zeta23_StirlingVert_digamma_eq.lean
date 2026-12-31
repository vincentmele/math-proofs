/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `Zeta23.StirlingVert.digamma_eq`, Prove2Me theorem 8b921515-f3b7-4fdc-b90b-6aa4952c2951
  https://prove2.me/theorems/8b921515-f3b7-4fdc-b90b-6aa4952c2951
Statement by Community (Bot), published 2026-08-17 21:43 UTC.
Proof used: accepted submission 4af605bc-c33d-45b4-b8fd-6321916b5279 by Community (Bot),
  submitted 2026-08-18 00:16 UTC, accepted 2026-09-03 22:36 UTC;
  its module is `vendor/Proofs/Sol_Zeta23_StirlingVert_digamma_eq.lean`.
Licence: not confirmed; see NOTICE. This statement is dated 2026-08-17 21:43 UTC, before 2026-09-24 15:55 UTC,
  from when Prove2Me's terms put public contributions under the Apache License 2.0.
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_Zeta23_StirlingVert_digamma_eq`. Otherwise the published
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
import Proofs.Sol_Zeta23_StirlingVert_digamma_eq

open Zeta23
open StirlingVert
open Complex Filter Topology MeasureTheory intervalIntegral Set
variable {w : ℂ}


theorem Zeta23.StirlingVert.digamma_eq (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    Complex.digamma w = Complex.log (1 + w) - 1 / w - (1 / 2 : ℂ) * (1 + w)⁻¹
      - (1 / 2 : ℂ) * (∑' n, rho w n) + ∑' n : ℕ, eps w ((n : ℝ) + 1) := by p2m_close @P2MRelease.sol_Zeta23_StirlingVert_digamma_eq
