/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichael.p186t_large`, Prove2Me theorem 0a0528c6-f967-5d26-9736-9d165440ec2a
  https://prove2.me/theorems/0a0528c6-f967-5d26-9736-9d165440ec2a
Statement by vincentmele, published 2026-12-23 09:05 UTC.
Proof used: accepted submission f49788b6-b8f7-40fc-a289-ed138dbf62cf by vincentmele,
  submitted 2026-12-23 09:07 UTC, accepted 2026-12-23 09:09 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichael_p186t_large.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-23 09:05 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichael_p186t_large`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186t_large

namespace ABCarmichael

theorem p186t_large (q : ℕ) (j : ℤ) (t z : ℝ) (hq : 1 ≤ q) (hqz : (q : ℝ) < z)
    (hj : IsCoprime j (q : ℤ)) (ht : 0 ≤ t) (hz : 200 * q < z) :
    ({p : ℕ | p.Prime ∧ t < p ∧ (p : ℝ) ≤ t + z ∧ (p : ℤ) ≡ j [ZMOD q]}.ncard : ℝ) ≤
      2 * z / ((Nat.totient q : ℝ) * Real.log (z / q)) := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186t_large

end ABCarmichael
