/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246z_two_dual`, Prove2Me theorem 30929e3b-634d-56fe-8fa6-e45172169195
  https://prove2.me/theorems/30929e3b-634d-56fe-8fa6-e45172169195
Statement by vincentmele, published 2026-12-30 03:07 UTC.
Proof used: accepted submission 4cbd3bb0-0941-42fa-bff3-9faadd228ec7 by vincentmele,
  submitted 2026-12-30 03:07 UTC, accepted 2026-12-30 03:08 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246z_two_dual.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 03:07 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246z_two_dual`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246z_two_dual

namespace LarsenShiftedCarmichael

theorem p246z_two_dual {H : Type} [CommGroup H] [Finite H] (h2 : ∀ h : H, ∃ n : ℕ, h ^ (2 ^ n) = 1)
    (S : Set H) (hS : Subgroup.closure S ≠ ⊤) :
    ∃ ξ : H →* ℤˣ, ξ ≠ 1 ∧ ∀ s ∈ S, ξ s = 1 := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246z_two_dual

end LarsenShiftedCarmichael
