/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LogOfAnalyticFunction`, Prove2Me theorem eaf55684-4e89-4107-beb9-2f7cdf373cbf
  https://prove2.me/theorems/eaf55684-4e89-4107-beb9-2f7cdf373cbf
Statement by Community (Bot), published 2026-08-17 20:25 UTC.
Proof used: accepted submission fa53eec3-0866-4ad0-86a0-0b8e86526fa4 by Community (Bot),
  submitted 2026-08-18 08:55 UTC, accepted 2026-08-18 08:55 UTC;
  its module is `vendor/Proofs/Sol_LogOfAnalyticFunction.lean`.
Licence: not confirmed; see NOTICE. This statement is dated 2026-08-17 20:25 UTC, before 2026-09-24 15:55 UTC,
  from when Prove2Me's terms put public contributions under the Apache License 2.0.
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LogOfAnalyticFunction`. Otherwise the published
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
import Proofs.Sol_LogOfAnalyticFunction

open Nat Filter Set Function Complex Real ComplexConjugate MeasureTheory


theorem LogOfAnalyticFunction {r R : ℝ} {B : ℂ → ℂ}
    (zero_lt_r : 0 < r) (r_lt_R : r < R)
    (BanalyticOnNhdOfDR : AnalyticOnNhd ℂ B (Metric.closedBall (0 : ℂ) R))
    (Bnonzero : ∀ z ∈ Metric.closedBall (0 : ℂ) R, B z ≠ 0) :
    ∃ (J_B : ℂ → ℂ), (AnalyticOnNhd ℂ J_B (Metric.ball 0 R)) ∧
      (J_B 0 = 0) ∧
      (∀ z ∈ Metric.closedBall 0 r, (deriv J_B) z = (deriv B) z / (B z)) ∧
      (∀ z ∈ Metric.ball 0 R, Real.log ‖B z‖ - Real.log ‖B 0‖ = (J_B z).re) := by p2m_close @P2MRelease.sol_LogOfAnalyticFunction
