/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `CarmichaelShort.borel_caratheodory_deriv`, Prove2Me theorem 0d495850-780e-5600-9ab6-e80f38e48f56
  https://prove2.me/theorems/0d495850-780e-5600-9ab6-e80f38e48f56
Statement by vincentmele, published 2026-12-22 21:23 UTC.
Proof used: accepted submission b863c7fc-01e4-46a8-9a94-fcd3d0971d02 by vincentmele,
  submitted 2026-12-23 06:30 UTC, accepted 2026-12-23 06:31 UTC;
  its module is `vendor/Proofs/Sol_CarmichaelShort_borel_caratheodory_deriv.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-22 21:23 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_CarmichaelShort_borel_caratheodory_deriv`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
import P2MRelease.Close
import Proofs.Sol_CarmichaelShort_borel_caratheodory_deriv
open Real Filter
open scoped Topology

namespace CarmichaelShort

theorem borel_caratheodory_deriv {F : ℂ → ℂ} {z₀ : ℂ} {R A : ℝ} (hR : 0 < R) (hA : 0 < A)
    (hF : DifferentiableOn ℂ F (Metric.ball z₀ R)) (h0 : F z₀ = 0)
    (hre : ∀ z ∈ Metric.ball z₀ R, (F z).re ≤ A) :
    ∀ z ∈ Metric.ball z₀ R, ‖deriv F z‖ ≤ 8 * A * R / (R - ‖z - z₀‖) ^ 2 := by
  p2m_close @P2MRelease.sol_CarmichaelShort_borel_caratheodory_deriv

end CarmichaelShort
