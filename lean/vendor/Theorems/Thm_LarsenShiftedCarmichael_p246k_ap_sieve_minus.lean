/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246k_ap_sieve_minus`, Prove2Me theorem c58e93d8-cfb0-5e0c-a8e6-7e495286b007
  https://prove2.me/theorems/c58e93d8-cfb0-5e0c-a8e6-7e495286b007
Statement by vincentmele, published 2026-12-29 21:06 UTC.
Proof used: accepted submission 7e9e28f2-03f5-44f7-9c2c-9c9f657d8bc4 by vincentmele,
  submitted 2026-12-29 21:08 UTC, accepted 2026-12-29 21:12 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246k_ap_sieve_minus.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 21:06 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246k_ap_sieve_minus`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246k_ap_sieve_minus

namespace LarsenShiftedCarmichael

theorem p246k_ap_sieve_minus (d r : ℕ) (b : ℤ) (x z : ℝ) (hd : 0 < d) (hdev : Even d) (hr : 0 < r)
    (hcop : Int.gcd (b * d - 1) r = 1) (hbr : Int.gcd b r = 1) :
    ∃ S : BoundingSieve,
      (∀ p ∈ S.prodPrimes.primeFactors, (p : ℝ) < z) ∧
      (∀ p : ℕ, p.Prime → p ∣ S.prodPrimes →
        S.nu p ≤ 1 / (p : ℝ) + 2 / (p : ℝ) ^ 2 ∧ S.nu p ≤ 1 / 2) ∧
      S.totalMass = (Nat.primeCounting ⌊(d : ℝ) * x⌋₊ : ℝ) / (Nat.totient (d * r) : ℝ) ∧
      (∀ e ∈ S.prodPrimes.divisors, |S.rem e| ≤ apError ((d : ℝ) * x) (d * r * e)) ∧
      S.siftedSum ≤
        ({k : ℕ | 1 ≤ k ∧ (k : ℝ) ≤ x ∧ (k : ℤ) ≡ b [ZMOD r] ∧ (d * k - 1).Prime ∧
          z ≤ (k.minFac : ℝ)}.ncard : ℝ) + 2 := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246k_ap_sieve_minus

end LarsenShiftedCarmichael
