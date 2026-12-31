/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.thm_1_8_from_route`, Prove2Me theorem b400c9f2-5929-534b-ad84-e05da2b5b168
  https://prove2.me/theorems/b400c9f2-5929-534b-ad84-e05da2b5b168
Statement by vincentmele, published 2026-12-29 18:25 UTC.
Proof used: accepted submission 044cfc63-f8f4-4d43-877a-ded74dddde50 by vincentmele,
  submitted 2026-12-29 20:45 UTC, accepted 2026-12-29 20:47 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_thm_1_8_from_route.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 18:25 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_thm_1_8_from_route`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_thm_1_8_from_route

namespace LarsenShiftedCarmichael

theorem thm_1_8_from_route (h17 : Prop1HoldsAllL0 (1 / 108)) (h96 : SquareMultiplierProperty)
    (m : ℕ) (hm : 0 < m) (r : ℤ) (hr : IsCompatible r m) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x ^ ((1 : ℝ) / 108 - ε) < (carmichaelCountAP r m x : ℝ) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_thm_1_8_from_route

end LarsenShiftedCarmichael
