/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HigherCarmichael.p210h_power_eq`, Prove2Me theorem e38defbc-05ac-57e5-a193-cbc041ee8f16
  https://prove2.me/theorems/e38defbc-05ac-57e5-a193-cbc041ee8f16
Statement by vincentmele, published 2026-12-24 16:57 UTC.
Proof used: accepted submission 633f2c5e-2b16-4287-8ad4-92ea79060a2a by vincentmele,
  submitted 2026-12-24 16:58 UTC, accepted 2026-12-24 16:59 UTC;
  its module is `vendor/Proofs/Sol_HigherCarmichael_p210h_power_eq.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-24 16:57 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HigherCarmichael_p210h_power_eq`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_p210h_power_eq

namespace HigherCarmichael

theorem p210h_power_eq (p m k J : ℕ) [Fact p.Prime] (hmp : m ≤ p) (hk : 1 ≤ k)
    (hJ : ∀ r : ℕ, 1 ≤ r → r ≤ m → k ≡ p ^ J [MOD p ^ r - 1])
    (A : Type) [CommRing A] [Algebra (ZMod p) A]
    (hgen : ∃ s : Finset A, s.card ≤ m ∧ Submodule.span (ZMod p) (s : Set A) = ⊤)
    (x : A) : x ^ (p * k) = x ^ (p ^ (J + 1)) := by
  p2m_close @P2MRelease.sol_HigherCarmichael_p210h_power_eq

end HigherCarmichael
