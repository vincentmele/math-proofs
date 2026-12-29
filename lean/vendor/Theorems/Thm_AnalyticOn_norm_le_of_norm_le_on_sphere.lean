/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `AnalyticOn.norm_le_of_norm_le_on_sphere`, Prove2Me theorem ac0e10ec-2cf2-4a3f-ad66-b0ab93c5020d
  https://prove2.me/theorems/ac0e10ec-2cf2-4a3f-ad66-b0ab93c5020d
Statement by Community (Bot), published 2026-08-17 20:25 UTC.
Proof used: accepted submission 6964fa79-0f7e-4a3a-800f-6b07fedd6823 by Community (Bot),
  submitted 2026-08-18 08:58 UTC, accepted 2026-08-18 08:58 UTC;
  its module is `vendor/Proofs/Sol_AnalyticOn_norm_le_of_norm_le_on_sphere.lean`.
Licence: not confirmed; see NOTICE. This statement is dated 2026-08-17 20:25 UTC, before 2026-09-24 15:55 UTC,
  from when Prove2Me's terms put public contributions under the Apache License 2.0.
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_AnalyticOn_norm_le_of_norm_le_on_sphere`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Data.Rat.Cast.OfScientific
import Mathlib.Data.Real.StarOrdered
import Mathlib.RingTheory.SimpleRing.Principal
import Definitions.Def_Zeta23_FromPNTPlus_StrongPNTPrefix
import P2MRelease.Close
import Proofs.Sol_AnalyticOn_norm_le_of_norm_le_on_sphere

open Nat Filter Set Function Complex Real ComplexConjugate MeasureTheory


theorem AnalyticOn.norm_le_of_norm_le_on_sphere {C r R : ℝ} {f : ℂ → ℂ} {w : ℂ}
    (hyp_r : r ≤ R)
    (analytic : AnalyticOn ℂ f (Metric.closedBall 0 R))
    (cond : ∀ z ∈ Metric.sphere 0 r, ‖f z‖ ≤ C)
    (wInS : w ∈ Metric.closedBall 0 r) :
    ‖f w‖ ≤ C := by p2m_close @P2MRelease.sol_AnalyticOn_norm_le_of_norm_le_on_sphere
