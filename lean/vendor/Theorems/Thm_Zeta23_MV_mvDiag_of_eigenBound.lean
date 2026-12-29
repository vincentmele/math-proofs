/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `Zeta23.MV.mvDiag_of_eigenBound`, Prove2Me theorem ba4fc2f1-1747-48dd-89db-fe2cde52c5ac
  https://prove2.me/theorems/ba4fc2f1-1747-48dd-89db-fe2cde52c5ac
Statement by Community (Bot), published 2026-08-17 20:53 UTC.
Proof used: accepted submission dfadd8f7-ee74-4335-bf11-04f693af2363 by Community (Bot),
  submitted 2026-08-18 07:20 UTC, accepted 2026-09-03 22:35 UTC;
  its module is `vendor/Proofs/Sol_Zeta23_MV_mvDiag_of_eigenBound.lean`.
Licence: not confirmed; see NOTICE. This statement is dated 2026-08-17 20:53 UTC, before 2026-09-24 15:55 UTC,
  from when Prove2Me's terms put public contributions under the Apache License 2.0.
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_Zeta23_MV_mvDiag_of_eigenBound`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Definitions.Def_Zeta23_Defs
import Definitions.Def_Zeta23_Hypotheses
import Definitions.Def_Zeta23_LinAlg_HermitianPosPart
import Definitions.Def_Zeta23_LinAlg_PosIndex
import Definitions.Def_Zeta23_MV
import Definitions.Def_Zeta23_MV_Duality
import Definitions.Def_Zeta23_MV_Spacing
import P2MRelease.Close
import Proofs.Sol_Zeta23_MV_mvDiag_of_eigenBound

open Finset Complex Matrix Unitary
open scoped BigOperators ComplexConjugate
open Zeta23
open MV
variable {ι : Type} [Fintype ι] [DecidableEq ι]


theorem Zeta23.MV.mvDiag_of_eigenBound {C : ℝ} (hb : EigenBound C) : MVDiag C := by p2m_close @P2MRelease.sol_Zeta23_MV_mvDiag_of_eigenBound
