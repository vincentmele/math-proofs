/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246n_eu_genfun`, Prove2Me theorem 3b15dd37-24d5-55aa-bb38-15c89e48242a
  https://prove2.me/theorems/3b15dd37-24d5-55aa-bb38-15c89e48242a
Statement by vincentmele, published 2026-12-30 05:24 UTC.
Proof used: accepted submission a0799a56-b5ea-4975-8390-850e61c2ed9d by vincentmele,
  submitted 2026-12-30 05:25 UTC, accepted 2026-12-30 05:27 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246n_eu_genfun.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 05:24 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246n_eu_genfun`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246n_eu_genfun

namespace LarsenShiftedCarmichael

theorem p246n_eu_genfun (g : ℕ) (d : Fin g → ℕ) (hd : ∀ i, 1 ≤ d i) :
    PowerSeries.mk (fun k => (Nat.card {e : Fin g → ℕ // ∑ i, e i * d i = k} : ℝ)) *
      ∏ i, (1 - PowerSeries.X ^ d i) = 1 := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246n_eu_genfun

end LarsenShiftedCarmichael
