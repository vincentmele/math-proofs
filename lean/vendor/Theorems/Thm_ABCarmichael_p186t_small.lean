/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichael.p186t_small`, Prove2Me theorem ab044b55-64e0-5faa-a896-bde0437baf34
  https://prove2.me/theorems/ab044b55-64e0-5faa-a896-bde0437baf34
Statement by vincentmele, published 2026-12-23 09:04 UTC.
Proof used: accepted submission e9de367f-1098-45c7-b750-f291516645dc by vincentmele,
  submitted 2026-12-23 09:07 UTC, accepted 2026-12-23 09:08 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichael_p186t_small.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-23 09:04 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichael_p186t_small`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186t_small

namespace ABCarmichael

theorem p186t_small (q : ℕ) (j : ℤ) (t z : ℝ) (hq : 1 ≤ q) (hqz : (q : ℝ) < z)
    (hj : IsCoprime j (q : ℤ)) (ht : 0 ≤ t) (hz : z ≤ 200 * q) :
    ({p : ℕ | p.Prime ∧ t < p ∧ (p : ℝ) ≤ t + z ∧ (p : ℤ) ≡ j [ZMOD q]}.ncard : ℝ) ≤
      2 * z / ((Nat.totient q : ℝ) * Real.log (z / q)) := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186t_small

end ABCarmichael
