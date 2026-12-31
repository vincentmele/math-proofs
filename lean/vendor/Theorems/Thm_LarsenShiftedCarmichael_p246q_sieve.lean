/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246q_sieve`, Prove2Me theorem 152c6cd4-0044-5c49-acfa-ad9e7d5c0e55
  https://prove2.me/theorems/152c6cd4-0044-5c49-acfa-ad9e7d5c0e55
Statement by vincentmele, published 2026-12-29 21:42 UTC.
Proof used: accepted submission 474d6bee-b2fc-404c-8fba-e4ebac705cbb by vincentmele,
  submitted 2026-12-29 21:45 UTC, accepted 2026-12-29 21:46 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246q_sieve.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 21:42 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246q_sieve`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246q_sieve

namespace LarsenShiftedCarmichael

theorem p246q_sieve (S : Finset ℕ) (Z : ℕ) (hS : ∀ q ∈ S, q.Prime ∧ 3 ≤ q) (hZ : 2 ≤ Z) :
    ∃ B : BoundingSieve,
      B.prodPrimes = ∏ q ∈ S, q ∧
      (∀ p : ℕ, p.Prime → p ∣ B.prodPrimes → B.nu p = 1 / ((p : ℝ) - 1)) ∧
      B.totalMass = (∫ t in (2 : ℝ)..((2 * Z : ℕ) : ℝ), 1 / Real.log t) -
        (∫ t in (2 : ℝ)..(Z : ℝ), 1 / Real.log t) ∧
      (∀ e ∈ B.prodPrimes.divisors, |B.rem e| ≤
        |((((Finset.range (2 * Z + 1)).filter (fun p : ℕ => p.Prime ∧ p ≡ 1 [MOD e])).card : ℕ) : ℝ) -
          (∫ t in (2 : ℝ)..((2 * Z : ℕ) : ℝ), 1 / Real.log t) / (Nat.totient e : ℝ)| +
        |((((Finset.range (Z + 1)).filter (fun p : ℕ => p.Prime ∧ p ≡ 1 [MOD e])).card : ℕ) : ℝ) -
          (∫ t in (2 : ℝ)..(Z : ℝ), 1 / Real.log t) / (Nat.totient e : ℝ)|) ∧
      B.siftedSum = ((((Finset.Ioc Z (2 * Z)).filter
        (fun p : ℕ => p.Prime ∧ ∀ q ∈ S, ¬ q ∣ p - 1)).card : ℕ) : ℝ) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246q_sieve

end LarsenShiftedCarmichael
