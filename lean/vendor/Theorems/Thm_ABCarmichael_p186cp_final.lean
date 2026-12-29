/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichael.p186cp_final`, Prove2Me theorem eaa1e2a7-c30a-502d-b3a2-23fc3065f4bb
  https://prove2.me/theorems/eaa1e2a7-c30a-502d-b3a2-23fc3065f4bb
Statement by vincentmele, published 2026-12-23 04:41 UTC.
Proof used: accepted submission 31234575-58cf-4a6b-b6cb-e9825c9393b0 by vincentmele,
  submitted 2026-12-23 04:58 UTC, accepted 2026-12-23 04:59 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichael_p186cp_final.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-23 04:41 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichael_p186cp_final`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186cp_final
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem p186cp_final (x α e δ m nn Lp D : ℝ) (k : ℕ) (hx : 1 < x) (he : 0 < e) (hα : 0 ≤ α)
    (hm : 0 < m) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hδe : δ ≤ e / 12)
    (hnn : 0 < nn) (hq : (1 - α - e / 2) * Real.log x ≤ Real.log (nn / m))
    (hLp : 0 < Lp) (hLD : Lp ≤ D)
    (hD : Real.log (2 * D) ≤ e / 4 * m * Real.log x) :
    (x ^ ((1 + 2 * δ) * m)) ^ (1 - α - e) ≤
      (2 : ℝ) ^ k / (2 * Lp) * (nn / m) ^ ((1 - δ) * m) := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186cp_final

end ABCarmichael
