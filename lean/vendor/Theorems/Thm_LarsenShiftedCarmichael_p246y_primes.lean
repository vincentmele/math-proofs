/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246y_primes`, Prove2Me theorem 2722f752-63ed-50b3-bc97-245c054b8efb
  https://prove2.me/theorems/2722f752-63ed-50b3-bc97-245c054b8efb
Statement by vincentmele, published 2026-12-29 22:59 UTC.
Proof used: accepted submission 07f549d3-13d0-4113-a724-b5167652aeb0 by vincentmele,
  submitted 2026-12-29 23:01 UTC, accepted 2026-12-29 23:03 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246y_primes.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 22:59 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246y_primes`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246y_primes

namespace LarsenShiftedCarmichael

theorem p246y_primes (q g : ℕ) (hq : 0 < q) (hgodd : Odd g) (n : ℕ) (as : ℕ → ℤ)
    (has : ∀ i < n, Int.gcd (as i) (Nat.lcm q 4) = 1 ∧ as i ≡ 3 [ZMOD 4] ∧
      ∀ ℓ ∈ q.primeFactors, ℓ ≠ 2 → ¬ (ℓ : ℤ) ∣ as i - 1) :
    ∃ S : Finset ℕ, S.card = n ∧
      (∀ p ∈ S, p.Prime ∧ p % 4 = 3 ∧ max 3 (max q g) < p ∧
        Nat.Coprime ((p - 1) / 2) (3 * q * g * ∏ p' ∈ S, p')) ∧
      ((∏ p ∈ S, p : ℕ) : ℤ) ≡ ∏ i ∈ Finset.range n, as i [ZMOD q] := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246y_primes

end LarsenShiftedCarmichael
