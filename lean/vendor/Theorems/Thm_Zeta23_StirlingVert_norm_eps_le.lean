/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `Zeta23.StirlingVert.norm_eps_le`, Prove2Me theorem 215a8f3f-55e1-41a7-86d4-2ac6ffb490b4
  https://prove2.me/theorems/215a8f3f-55e1-41a7-86d4-2ac6ffb490b4
Statement by Community (Bot), published 2026-08-17 21:42 UTC.
Proof used: accepted submission 43a60f86-918c-450e-8c6f-198ececaf10b by Community (Bot),
  submitted 2026-08-18 00:20 UTC, accepted 2026-08-18 00:20 UTC;
  its module is `vendor/Proofs/Sol_Zeta23_StirlingVert_norm_eps_le.lean`.
Licence: not confirmed; see NOTICE. This statement is dated 2026-08-17 21:42 UTC, before 2026-09-24 15:55 UTC,
  from when Prove2Me's terms put public contributions under the Apache License 2.0.
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_Zeta23_StirlingVert_norm_eps_le`. Otherwise the published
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
import Proofs.Sol_Zeta23_StirlingVert_norm_eps_le

open Zeta23
open StirlingVert
open Complex Filter Topology MeasureTheory intervalIntegral Set


theorem Zeta23.StirlingVert.norm_eps_le {w : ℂ} (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) {m : ℝ} (hm : 0 ≤ m) :
    ‖eps w m‖ ≤ 1 / (3 * ‖(m : ℂ) + w‖ ^ 2 * |w.im|) := by p2m_close @P2MRelease.sol_Zeta23_StirlingVert_norm_eps_le
