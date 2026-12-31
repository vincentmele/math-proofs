/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246a_lc_prime`, Prove2Me theorem 4c3f41eb-dc30-5afe-ab3b-6fc322fc8f89
  https://prove2.me/theorems/4c3f41eb-dc30-5afe-ab3b-6fc322fc8f89
Statement by vincentmele, published 2026-12-30 19:11 UTC.
Proof used: accepted submission 1ac55b49-52ab-48b5-bf44-3c8a20401728 by vincentmele,
  submitted 2026-12-30 19:24 UTC, accepted 2026-12-30 19:26 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246a_lc_prime.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 19:11 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246a_lc_prime`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246a_lc_prime

namespace LarsenShiftedCarmichael

theorem p246a_lc_prime (q g : ℕ) (hq : 0 < q) (hgodd : Odd g) (a₁ : ℤ)
    (ha : Int.gcd a₁ (Nat.lcm q 4) = 1) (ha4 : a₁ ≡ 1 [ZMOD 4])
    (ha1 : ∀ ℓ ∈ q.primeFactors, ℓ ≠ 2 → ¬ (ℓ : ℤ) ∣ a₁ + 1) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ (p : ℤ) ≡ a₁ [ZMOD (Nat.lcm q 4 : ℕ)] ∧ p % 4 = 1 ∧
      Nat.Coprime ((p + 1) / 2) (3 * q * g * p) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246a_lc_prime

end LarsenShiftedCarmichael
