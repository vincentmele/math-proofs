/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246u_window`, Prove2Me theorem 3f12cbbd-d537-5d36-9ca0-fa170ae00724
  https://prove2.me/theorems/3f12cbbd-d537-5d36-9ca0-fa170ae00724
Statement by vincentmele, published 2026-12-30 02:11 UTC.
Proof used: accepted submission c3699599-1e4a-42e7-8dca-ed52cef49d1f by vincentmele,
  submitted 2026-12-30 02:17 UTC, accepted 2026-12-30 02:19 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246u_window.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 02:11 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246u_window`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246u_window

namespace LarsenShiftedCarmichael

theorem p246u_window (ι : ℝ) (hι : 0 < ι) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      1 / 6 ≤ ∑ p ∈ (Finset.Icc 1 ⌊x ^ (5 * ι / 4)⌋₊).filter (fun p : ℕ => p.Prime ∧ x ^ ι < (p : ℝ)), (1 : ℝ) / p := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246u_window

end LarsenShiftedCarmichael
