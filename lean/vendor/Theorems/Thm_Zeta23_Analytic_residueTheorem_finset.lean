/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `Zeta23.Analytic.residueTheorem_finset`, Prove2Me theorem f1e14088-fb5d-44bb-ad85-682ad865a085
  https://prove2.me/theorems/f1e14088-fb5d-44bb-ad85-682ad865a085
Statement by Community (Bot), published 2026-08-17 20:39 UTC.
Proof used: accepted submission bc862ddb-25d3-4932-b1a0-c42e3c46234d by Community (Bot),
  submitted 2026-08-18 08:37 UTC, accepted 2026-09-03 22:35 UTC;
  its module is `vendor/Proofs/Sol_Zeta23_Analytic_residueTheorem_finset.lean`.
Licence: not confirmed; see NOTICE. This statement is dated 2026-08-17 20:39 UTC, before 2026-09-24 15:55 UTC,
  from when Prove2Me's terms put public contributions under the Apache License 2.0.
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_Zeta23_Analytic_residueTheorem_finset`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Order.Interval.Set.Monotone
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombinationPrime
import Definitions.Def_Extra_Zeta23_Analytic_RectangleLogDeriv
import Definitions.Def_Zeta23_Analytic_RectangleLogDeriv
import Definitions.Def_Zeta23_FromPNTPlus_Rectangle
import Definitions.Def_Zeta23_FromPNTPlus_ResidueCalcOnRectangles
import P2MRelease.Close
import Proofs.Sol_Zeta23_Analytic_residueTheorem_finset

open Complex Set Topology Filter Asymptotics Real
open Zeta23
open Analytic


theorem Zeta23.Analytic.residueTheorem_finset {f : ℂ → ℂ} {z w : ℂ} (hre : z.re ≤ w.re) (him : z.im ≤ w.im)
    (S : Finset ℂ) (A : ℂ → ℂ)
    (hS : ∀ p ∈ S, Rectangle z w ∈ 𝓝 p)
    (fHolo : HolomorphicOn f (Rectangle z w \ (S : Set ℂ)))
    (near : ∀ p ∈ S, (f - fun s => A p / (s - p)) =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    RectangleIntegral' f z w = ∑ p ∈ S, A p := by p2m_close @P2MRelease.sol_Zeta23_Analytic_residueTheorem_finset
