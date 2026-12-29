/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HigherCarmichael.p210h_exponent`, Prove2Me theorem 5d49d222-d4d8-546a-a2b3-d67f84b90ae2
  https://prove2.me/theorems/5d49d222-d4d8-546a-a2b3-d67f84b90ae2
Statement by vincentmele, published 2026-12-24 16:57 UTC.
Proof used: accepted submission baefa3be-9cc8-4e98-a887-46486c7cf30a by vincentmele,
  submitted 2026-12-24 16:57 UTC, accepted 2026-12-24 16:58 UTC;
  its module is `vendor/Proofs/Sol_HigherCarmichael_p210h_exponent.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-24 16:57 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HigherCarmichael_p210h_exponent`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_p210h_exponent

namespace HigherCarmichael

theorem p210h_exponent (m p k : ℕ) (hp : 2 ≤ p)
    (h : ∀ r : ℕ, 1 ≤ r → r ≤ m → ∃ i : ℕ, k ≡ p ^ i [MOD p ^ r - 1]) :
    ∃ J : ℕ, ∀ r : ℕ, 1 ≤ r → r ≤ m → k ≡ p ^ J [MOD p ^ r - 1] := by
  p2m_close @P2MRelease.sol_HigherCarmichael_p210h_exponent

end HigherCarmichael
