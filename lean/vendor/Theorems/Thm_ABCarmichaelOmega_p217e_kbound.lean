/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichaelOmega.p217e_kbound`, Prove2Me theorem 2772bae6-7289-5bf6-bb6e-b3c50f5a09e6
  https://prove2.me/theorems/2772bae6-7289-5bf6-bb6e-b3c50f5a09e6
Statement by vincentmele, published 2026-12-25 04:38 UTC.
Proof used: accepted submission 18a96bb8-3a6e-4bad-ae47-d819e87231e6 by vincentmele,
  submitted 2026-12-25 04:41 UTC, accepted 2026-12-25 04:42 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichaelOmega_p217e_kbound.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-25 04:38 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichaelOmega_p217e_kbound`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_p217e_kbound

namespace ABCarmichaelOmega

theorem p217e_kbound (T K : ℝ) (hT : 135 ≤ T) (hK0 : 0 ≤ K) (hKT : K ≤ T) (k : ℕ)
    (hk : 8 * Real.log (300 * T) + 1 ≤ k) :
    60 * ((k : ℝ) + 1) * K * (0.71 : ℝ) ^ k ≤ 1 := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_p217e_kbound

end ABCarmichaelOmega
