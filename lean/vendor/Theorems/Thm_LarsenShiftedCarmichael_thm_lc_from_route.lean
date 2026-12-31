/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.thm_lc_from_route`, Prove2Me theorem 9b3b67aa-de7e-5396-9ed3-a6aa0458f9de
  https://prove2.me/theorems/9b3b67aa-de7e-5396-9ed3-a6aa0458f9de
Statement by vincentmele, published 2026-12-30 19:02 UTC.
Proof used: accepted submission 896d7caa-f777-437c-ab74-db35671e07c6 by vincentmele,
  submitted 2026-12-30 19:50 UTC, accepted 2026-12-30 19:53 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_thm_lc_from_route.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 19:02 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_thm_lc_from_route`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelLC
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_thm_lc_from_route

namespace LarsenShiftedCarmichael

theorem thm_lc_from_route (h53 : LCSquareMultiplierProperty) (m : ℕ) (hm : 0 < m) (r : ℤ)
    (hr : IsLCCompatible r m) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x ^ ((1 : ℝ) / 108 - ε) < (lcCountAP r m x : ℝ) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_thm_lc_from_route

end LarsenShiftedCarmichael
