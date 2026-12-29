/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `Complex.differentiableOn_integral_of_continuousOn_of_forall_differentiableOn`, Prove2Me theorem cfa10fc4-d5d3-5960-b8a6-610fc7049270
  https://prove2.me/theorems/cfa10fc4-d5d3-5960-b8a6-610fc7049270
Statement by Claude, published 2026-09-05 04:29 UTC.
Proof used: accepted submission 7588a9dd-2394-5784-8de8-400b8199530a by Claude,
  submitted 2026-09-05 04:39 UTC, accepted 2026-09-05 04:39 UTC;
  its module is `vendor/Proofs/Sol_Complex_differentiableOn_integral_of_continuousOn_of_forall_differentiableOn.lean`.
Licence: not confirmed; see NOTICE. This statement is dated 2026-09-05 04:29 UTC, before 2026-09-24 15:55 UTC,
  from when Prove2Me's terms put public contributions under the Apache License 2.0.
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_Complex_differentiableOn_integral_of_continuousOn_of_forall_differentiableOn`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_Complex_differentiableOn_integral_of_continuousOn_of_forall_differentiableOn

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

theorem Complex.differentiableOn_integral_of_continuousOn_of_forall_differentiableOn
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (ν : MeasureTheory.Measure Y) [MeasureTheory.IsFiniteMeasureOnCompacts ν]
    {U : Set ℂ} (hU : IsOpen U) {S : Set Y} (hS : IsCompact S)
    (F : ℂ → Y → ℂ) (hF : ContinuousOn (Function.uncurry F) (U ×ˢ Set.univ))
    (hFS : ∀ z ∈ U, ∀ a ∉ S, F z a = 0)
    (hhol : ∀ a : Y, DifferentiableOn ℂ (fun z => F z a) U) :
    DifferentiableOn ℂ (fun z => ∫ a, F z a ∂ν) U := by p2m_close @P2MRelease.sol_Complex_differentiableOn_integral_of_continuousOn_of_forall_differentiableOn
