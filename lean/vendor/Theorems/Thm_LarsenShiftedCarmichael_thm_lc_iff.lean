/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.thm_lc_iff`, Prove2Me theorem 02e89bda-47ae-50ba-b478-d7dd5c05707d
  https://prove2.me/theorems/02e89bda-47ae-50ba-b478-d7dd5c05707d
Statement by vincentmele, published 2026-12-30 19:03 UTC.
Proof used: accepted submission 3c5f633f-7034-482c-a891-8afdd7c6c541 by vincentmele,
  submitted 2026-12-30 19:54 UTC, accepted 2026-12-30 20:04 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_thm_lc_iff.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 19:03 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_thm_lc_iff`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelLC
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_thm_lc_iff

namespace LarsenShiftedCarmichael

theorem thm_lc_iff (m : ℕ) (hm : 0 < m) (r : ℤ) :
    (∃ n : ℕ, ABCarmichael.IsABCarmichael (-1) (-1) n ∧ (n : ℤ) ≡ r [ZMOD m]) ↔ IsLCCompatible r m := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_thm_lc_iff

end LarsenShiftedCarmichael
