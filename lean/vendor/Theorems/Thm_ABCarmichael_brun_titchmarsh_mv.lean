/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichael.brun_titchmarsh_mv`, Prove2Me theorem 8197add1-dd59-520d-8bc6-47720bf69a35
  https://prove2.me/theorems/8197add1-dd59-520d-8bc6-47720bf69a35
Statement by vincentmele, published 2026-12-22 20:40 UTC.
Proof used: accepted submission 53728fb5-7030-4c13-9bf7-c8dfe34ac0c9 by vincentmele,
  submitted 2026-12-23 09:08 UTC, accepted 2026-12-23 09:09 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichael_brun_titchmarsh_mv.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-22 20:40 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichael_brun_titchmarsh_mv`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_brun_titchmarsh_mv
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem brun_titchmarsh_mv (q : ℕ) (j : ℤ) (t z : ℝ) (hq : 1 ≤ q) (hqz : (q : ℝ) < z)
    (hj : IsCoprime j (q : ℤ)) (ht : 0 ≤ t) :
    ({p : ℕ | p.Prime ∧ t < p ∧ (p : ℝ) ≤ t + z ∧ (p : ℤ) ≡ j [ZMOD q]}.ncard : ℝ) ≤
      2 * z / ((Nat.totient q : ℝ) * Real.log (z / q)) := by
  p2m_close @P2MRelease.sol_ABCarmichael_brun_titchmarsh_mv

end ABCarmichael
