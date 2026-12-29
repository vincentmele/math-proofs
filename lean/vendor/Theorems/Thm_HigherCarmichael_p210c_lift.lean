/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HigherCarmichael.p210c_lift`, Prove2Me theorem cbaf4b44-2841-5078-b677-61be517a8fb0
  https://prove2.me/theorems/cbaf4b44-2841-5078-b677-61be517a8fb0
Statement by vincentmele, published 2026-12-24 17:02 UTC.
Proof used: accepted submission 3bd8c841-93f2-4d40-bd26-4bdc71bf0286 by vincentmele,
  submitted 2026-12-24 17:06 UTC, accepted 2026-12-24 17:06 UTC;
  its module is `vendor/Proofs/Sol_HigherCarmichael_p210c_lift.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-24 17:02 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HigherCarmichael_p210c_lift`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_p210c_lift
open Real Filter
open scoped Topology

namespace HigherCarmichael

theorem p210c_lift (ℓ k : ℕ) (hℓ : ℓ.Prime) (h3 : ℓ ≠ 3) (p q : ℤ) (hpq : (ℓ : ℤ) ∣ q - p)
    (hp : (ℓ : ℤ) ^ k ∣ p ^ 3 - 1) (hq : (ℓ : ℤ) ^ k ∣ q ^ 3 - 1) : (ℓ : ℤ) ^ k ∣ q - p := by
  p2m_close @P2MRelease.sol_HigherCarmichael_p210c_lift

end HigherCarmichael
