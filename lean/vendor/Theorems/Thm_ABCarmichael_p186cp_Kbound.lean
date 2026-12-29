/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichael.p186cp_Kbound`, Prove2Me theorem d9212003-b65b-5ef5-a265-1d81f1436155
  https://prove2.me/theorems/d9212003-b65b-5ef5-a265-1d81f1436155
Statement by vincentmele, published 2026-12-23 04:42 UTC.
Proof used: accepted submission aff9a58e-6fe5-4f19-959f-e73743efa151 by vincentmele,
  submitted 2026-12-23 04:58 UTC, accepted 2026-12-23 04:58 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichael_p186cp_Kbound.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-23 04:42 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichael_p186cp_Kbound`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186cp_Kbound
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem p186cp_Kbound (x e₁ : ℝ) (hx : 1 < x) (hl : 1 ≤ Real.log x) (he₁ : 0 < e₁) (N : ℝ)
    (hN : x ^ (1 - e₁) ≤ N) (k : ℕ) (hk : 3 * (Real.log 1620 + e₁ * Real.log x) ≤ k) :
    3 / 2 * (15 * x / ((1 / 3 : ℝ) ^ 2 * N * Real.log x)) * (0.71 : ℝ) ^ k ≤ 1 / 8 := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186cp_Kbound

end ABCarmichael
