/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246g_l2_ap_sieve`, Prove2Me theorem e07fd86e-10ab-53b6-bb5f-dda757f29478
  https://prove2.me/theorems/e07fd86e-10ab-53b6-bb5f-dda757f29478
Statement by vincentmele, published 2026-12-29 17:43 UTC.
Proof used: accepted submission e6bb6c21-0a69-4f9d-bdc6-d4a11b3bfda3 by vincentmele,
  submitted 2026-12-29 17:53 UTC, accepted 2026-12-29 17:55 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246g_l2_ap_sieve.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 17:43 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246g_l2_ap_sieve`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246g_l2_ap_sieve

namespace LarsenShiftedCarmichael

theorem p246g_l2_ap_sieve (d r : ℕ) (b : ℤ) (x z : ℝ) (hd : 0 < d) (hdev : Even d) (hr : 0 < r)
    (hcop : Int.gcd (b * d + 1) r = 1) (hbr : Int.gcd b r = 1) :
    ∃ S : BoundingSieve,
      (∀ p ∈ S.prodPrimes.primeFactors, (p : ℝ) < z) ∧
      (∀ p : ℕ, p.Prime → p ∣ S.prodPrimes →
        S.nu p ≤ 1 / (p : ℝ) + 2 / (p : ℝ) ^ 2 ∧ S.nu p ≤ 1 / 2) ∧
      S.totalMass = (Nat.primeCounting ⌊(d : ℝ) * x⌋₊ : ℝ) / (Nat.totient (d * r) : ℝ) ∧
      (∀ e ∈ S.prodPrimes.divisors, |S.rem e| ≤ apError ((d : ℝ) * x) (d * r * e)) ∧
      S.siftedSum ≤
        ({k : ℕ | 1 ≤ k ∧ (k : ℝ) ≤ x ∧ (k : ℤ) ≡ b [ZMOD r] ∧ (d * k + 1).Prime ∧
          z ≤ (k.minFac : ℝ)}.ncard : ℝ) + 1 := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246g_l2_ap_sieve

end LarsenShiftedCarmichael
