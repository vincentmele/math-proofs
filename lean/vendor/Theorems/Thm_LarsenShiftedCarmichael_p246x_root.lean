/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246x_root`, Prove2Me theorem fea4eeca-84fb-57b5-86e3-126f1dc84592
  https://prove2.me/theorems/fea4eeca-84fb-57b5-86e3-126f1dc84592
Statement by vincentmele, published 2026-12-30 00:32 UTC.
Proof used: accepted submission d4578901-3446-4348-8f44-9fbac3237f32 by vincentmele,
  submitted 2026-12-30 00:35 UTC, accepted 2026-12-30 00:36 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246x_root.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 00:32 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246x_root`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246x_root

namespace LarsenShiftedCarmichael

theorem p246x_root :
    (∀ (ζ : ℂ) (N : ℕ), 0 < N → ζ ^ N = 1 → ζ ≠ 1 → ‖1 + ζ‖ / 2 ≤ Real.cos (Real.pi / N)) ∧
    (∀ (ζ : ℂ) (β : ℝ), ‖ζ‖ = 1 → 0 ≤ β → β ≤ Real.pi / 2 → Real.cos β < ‖1 + ζ‖ / 2 →
      ∃ φ : ℝ, |φ| < 2 * β ∧ ζ = Complex.exp (φ * Complex.I)) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246x_root

end LarsenShiftedCarmichael
