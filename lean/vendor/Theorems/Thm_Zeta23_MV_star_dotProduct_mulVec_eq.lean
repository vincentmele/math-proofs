/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `Zeta23.MV.star_dotProduct_mulVec_eq`, Prove2Me theorem 0cbd2473-a4cb-4713-90d9-b84ce0620ed6
  https://prove2.me/theorems/0cbd2473-a4cb-4713-90d9-b84ce0620ed6
Statement by Community (Bot), published 2026-08-17 20:54 UTC.
Proof used: accepted submission 37a82edd-3666-4b2b-8afa-9cc948e6cb2d by Community (Bot),
  submitted 2026-08-18 07:22 UTC, accepted 2026-08-18 07:22 UTC;
  its module is `vendor/Proofs/Sol_Zeta23_MV_star_dotProduct_mulVec_eq.lean`.
Licence: not confirmed; see NOTICE. This statement is dated 2026-08-17 20:54 UTC, before 2026-09-24 15:55 UTC,
  from when Prove2Me's terms put public contributions under the Apache License 2.0.
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_Zeta23_MV_star_dotProduct_mulVec_eq`. Otherwise the published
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
import Proofs.Sol_Zeta23_MV_star_dotProduct_mulVec_eq

open Finset Complex Matrix Unitary
open scoped BigOperators ComplexConjugate
open Zeta23
open MV
variable {ι : Type} [Fintype ι] [DecidableEq ι]


theorem Zeta23.MV.star_dotProduct_mulVec_eq {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (x : ι → ℂ) :
    star x ⬝ᵥ (A *ᵥ x)
      = ((∑ i, hA.eigenvalues i *
          ‖(star (hA.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ x) i‖ ^ 2 : ℝ) : ℂ) := by p2m_close @P2MRelease.sol_Zeta23_MV_star_dotProduct_mulVec_eq
