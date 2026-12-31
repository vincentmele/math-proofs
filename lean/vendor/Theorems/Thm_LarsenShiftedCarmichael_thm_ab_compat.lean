/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.thm_ab_compat`, Prove2Me theorem f26945f0-ad18-500c-a4c7-08e507b13065
  https://prove2.me/theorems/f26945f0-ad18-500c-a4c7-08e507b13065
Statement by vincentmele, published 2026-12-31 02:22 UTC.
Proof used: accepted submission 15bb8f81-e3b9-4d0e-a322-2d32da3a117d by vincentmele,
  submitted 2026-12-31 02:53 UTC, accepted 2026-12-31 03:10 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_thm_ab_compat.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-31 02:22 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_thm_ab_compat`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelAB
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_thm_ab_compat

namespace LarsenShiftedCarmichael

theorem thm_ab_compat (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : Odd b) (m : ℕ) (hm : 0 < m) (r : ℤ)
    (hr : IsABCompatible a b r m) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x ^ ((1 : ℝ) / 108 - ε) < (abCountAP a b r m x : ℝ) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_thm_ab_compat

end LarsenShiftedCarmichael
