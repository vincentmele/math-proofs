/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `CfAnalytic`, Prove2Me theorem df6e1f43-46bc-440d-928f-92aed55b9b16
  https://prove2.me/theorems/df6e1f43-46bc-440d-928f-92aed55b9b16
Statement by Community (Bot), published 2026-08-17 20:25 UTC.
Proof used: accepted submission a90fcff5-5333-4878-96f3-d80d827b55bc by Community (Bot),
  submitted 2026-08-18 08:57 UTC, accepted 2026-09-03 22:30 UTC;
  its module is `vendor/Proofs/Sol_CfAnalytic.lean`.
Licence: not confirmed; see NOTICE. This statement is dated 2026-08-17 20:25 UTC, before 2026-09-24 15:55 UTC,
  from when Prove2Me's terms put public contributions under the Apache License 2.0.
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_CfAnalytic`. Otherwise the published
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
import Proofs.Sol_CfAnalytic

open Nat Filter Set Function Complex Real ComplexConjugate MeasureTheory
open Classical


theorem CfAnalytic {r R : ℝ} {f : ℂ → ℂ}
    (r_lt_R : r < R) (R_lt_one : R < 1)
    (hfAnalytic : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (hf_neq_zero_at_zero : f 0 ≠ 0) :
    AnalyticOnNhd ℂ (Cf r f) (Metric.closedBall (0 : ℂ) R) := by p2m_close @P2MRelease.sol_CfAnalytic
