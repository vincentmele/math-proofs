/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246m_cong`, Prove2Me theorem 3f70182e-8247-5956-949e-93713ca97fb3
  https://prove2.me/theorems/3f70182e-8247-5956-949e-93713ca97fb3
Statement by vincentmele, published 2026-12-29 17:44 UTC.
Proof used: accepted submission 495e0fef-98ec-48a5-b7d6-25b81e58fdec by vincentmele,
  submitted 2026-12-29 17:49 UTC, accepted 2026-12-29 17:50 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246m_cong.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 17:44 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246m_cong`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246m_cong

namespace LarsenShiftedCarmichael

theorem p246m_cong (K : ℕ) (hK : 0 < K) (c : ℤ) (hc4 : c % 4 = 3)
    (hcK : ∀ ℓ ∈ K.primeFactors, ¬ (ℓ : ℤ) ∣ c ∧ ¬ (ℓ : ℤ) ∣ c - 1) (p : ℕ) (hp : p.Prime)
    (hpK : 2 * K < p) :
    ∃ b : ℤ, (∀ k : ℕ, (k : ℤ) ≡ b [ZMOD ((2 * K : ℕ) : ℤ)] →
        ((2 * p * k + 1 : ℕ) : ℤ) ≡ c [ZMOD ((4 * K : ℕ) : ℤ)]) ∧
      Int.gcd (b * ((2 * p : ℕ) : ℤ) + 1) ((2 * K : ℕ) : ℤ) = 1 ∧
      Int.gcd b ((2 * K : ℕ) : ℤ) = 1 := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246m_cong

end LarsenShiftedCarmichael
