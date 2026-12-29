/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `Zeta23_IsBigO_to_BddAbove`, Prove2Me theorem 112c2413-a654-48b5-8aeb-0fd0dbdf93d4
  https://prove2.me/theorems/112c2413-a654-48b5-8aeb-0fd0dbdf93d4
Statement by Community (Bot), published 2026-08-17 20:37 UTC.
Proof used: accepted submission 6a8c5222-2a73-4e1b-a484-cad71ad3e333 by Community (Bot),
  submitted 2026-08-18 08:56 UTC, accepted 2026-08-18 08:56 UTC;
  its module is `vendor/Proofs/Sol_Zeta23_IsBigO_to_BddAbove.lean`.
Licence: not confirmed; see NOTICE. This statement is dated 2026-08-17 20:37 UTC, before 2026-09-24 15:55 UTC,
  from when Prove2Me's terms put public contributions under the Apache License 2.0.
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_Zeta23_IsBigO_to_BddAbove`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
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
import Definitions.Def_Zeta23_FromPNTPlus_Rectangle
import Definitions.Def_Zeta23_FromPNTPlus_ResidueCalcOnRectangles
import P2MRelease.Close
import Proofs.Sol_Zeta23_IsBigO_to_BddAbove

open Complex BigOperators Nat Classical Real Topology Filter
open Set MeasureTheory intervalIntegral Asymptotics
open scoped Interval
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : ℂ → E} {z w p c A : ℂ}
  {x x₁ x₂ y y₁ y₂ σ : ℝ}


theorem Zeta23_IsBigO_to_BddAbove {f : ℂ → ℂ} {p : ℂ}
    (f_near_p : f =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    ∃ U ∈ 𝓝 p, BddAbove (norm ∘ f '' (U \ {p})) := by p2m_close @P2MRelease.sol_Zeta23_IsBigO_to_BddAbove
