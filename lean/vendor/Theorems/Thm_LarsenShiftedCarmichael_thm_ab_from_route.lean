/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.thm_ab_from_route`, Prove2Me theorem bf06e643-1b3d-5c2d-b26c-78b1c8e66d80
  https://prove2.me/theorems/bf06e643-1b3d-5c2d-b26c-78b1c8e66d80
Statement by vincentmele, published 2026-12-31 02:21 UTC.
Proof used: accepted submission 1e325abf-2dea-4f79-8b76-5652a2f3cc6a by vincentmele,
  submitted 2026-12-31 02:51 UTC, accepted 2026-12-31 03:10 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_thm_ab_from_route.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-31 02:21 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_thm_ab_from_route`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelAB
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_thm_ab_from_route

namespace LarsenShiftedCarmichael

theorem thm_ab_from_route (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : Odd b) (hmult : ABSquareMultiplierProperty a b)
    (m : ℕ) (hm : 0 < m) (r : ℤ) (hr : IsABCompatible a b r m) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x ^ ((1 : ℝ) / 108 - ε) < (abCountAP a b r m x : ℝ) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_thm_ab_from_route

end LarsenShiftedCarmichael
