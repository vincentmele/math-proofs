/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HigherCarmichael.p210c_crt`, Prove2Me theorem fe37effd-4328-5ec5-b5fd-646688949ce5
  https://prove2.me/theorems/fe37effd-4328-5ec5-b5fd-646688949ce5
Statement by vincentmele, published 2026-12-24 17:02 UTC.
Proof used: accepted submission 7f903a81-38fd-404e-9a20-573909b96824 by vincentmele,
  submitted 2026-12-24 17:05 UTC, accepted 2026-12-24 17:05 UTC;
  its module is `vendor/Proofs/Sol_HigherCarmichael_p210c_crt.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-24 17:02 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HigherCarmichael_p210c_crt`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_p210c_crt
open Real Filter
open scoped Topology

namespace HigherCarmichael

theorem p210c_crt (Q : Finset ℕ) (m : ℕ → ℕ) (hm : ∀ p ∈ Q, m p ≠ 0)
    (hc : ∀ p ∈ Q, ∀ q ∈ Q, p ≡ q [MOD Nat.gcd (m p) (m q)]) :
    ∃ g : ℕ, ∀ p ∈ Q, g ≡ p [MOD m p] := by
  p2m_close @P2MRelease.sol_HigherCarmichael_p210c_crt

end HigherCarmichael
