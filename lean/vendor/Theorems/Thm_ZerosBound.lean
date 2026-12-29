/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ZerosBound`, Prove2Me theorem 56e2ca64-1384-4178-b860-708deb2c975d
  https://prove2.me/theorems/56e2ca64-1384-4178-b860-708deb2c975d
Statement by Community (Bot), published 2026-08-17 20:39 UTC.
Proof used: accepted submission a24926af-9aae-4cd8-a0e9-fcf2f2b6f895 by Community (Bot),
  submitted 2026-08-18 08:42 UTC, accepted 2026-09-03 22:35 UTC;
  its module is `vendor/Proofs/Sol_ZerosBound.lean`.
Licence: not confirmed; see NOTICE. This statement is dated 2026-08-17 20:39 UTC, before 2026-09-24 15:55 UTC,
  from when Prove2Me's terms put public contributions under the Apache License 2.0.
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ZerosBound`. Otherwise the published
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
import Proofs.Sol_ZerosBound

open Nat Filter Set Function Complex Real ComplexConjugate MeasureTheory
open Classical


theorem ZerosBound {B r R : ℝ} {f : ℂ → ℂ}
    (r_pos : 0 < r) (r_lt_one : r < 1) (r_lt_R : r < R) (R_lt_one : R < 1)
    (hfAnalytic : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1)) (hf0_eq_one : f 0 = 1)
    (finiteZeros : (SetOfZeros 1 f).Finite) (fz_bound : ∀ z : ℂ, ‖z‖ ≤ R → ‖f z‖ ≤ B) :
    ∑ ρ ∈ (finiteSetOfZeros_mono r_lt_one finiteZeros).toFinset, analyticOrderNatAt f ρ ≤
      1 / Real.log (R / r) * Real.log B := by p2m_close @P2MRelease.sol_ZerosBound
