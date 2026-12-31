/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246h_sieve_lower_half`, Prove2Me theorem 9f966d3b-53dd-596b-8559-0c8dd83b23a3
  https://prove2.me/theorems/9f966d3b-53dd-596b-8559-0c8dd83b23a3
Statement by vincentmele, published 2026-12-29 21:48 UTC.
Proof used: accepted submission d0b1851c-3a64-42ac-9516-f0129d54a4dc by vincentmele,
  submitted 2026-12-29 21:49 UTC, accepted 2026-12-29 21:55 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246h_sieve_lower_half.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 21:48 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246h_sieve_lower_half`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246h_sieve_lower_half

namespace LarsenShiftedCarmichael

theorem p246h_sieve_lower_half :
    ∃ (C : ℝ → ℝ) (γ : ℝ), 0 < γ ∧ ∀ (S : BoundingSieve) (K : ℝ), 1 ≤ K → 0 ≤ S.totalMass →
    (∀ z₁ z₂ : ℝ, 2 ≤ z₁ → z₁ ≤ z₂ →
      ∏ p ∈ S.prodPrimes.primeFactors.filter (fun p : ℕ => z₁ ≤ (p : ℝ) ∧ (p : ℝ) < z₂),
        (1 - S.nu p)⁻¹ ≤
        Real.sqrt (Real.log z₂ / Real.log z₁) * (1 + K / Real.log z₁)) →
    ∀ (D : ℕ) (z : ℝ), 2 ≤ z → (∀ p ∈ S.prodPrimes.primeFactors, (p : ℝ) < z) →
      1 ≤ Real.log D / Real.log z → Real.log D / Real.log z ≤ 3 →
      S.totalMass * (∏ p ∈ S.prodPrimes.primeFactors, (1 - S.nu p)) *
          (Real.sqrt 2 * Real.sqrt (Real.log D / Real.log z - 1) / (Real.log D / Real.log z) -
            C K * Real.log z ^ (-γ)) -
        ∑ d ∈ S.prodPrimes.divisors.filter (fun d : ℕ => d < D), |S.rem d| ≤ S.siftedSum := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246h_sieve_lower_half

end LarsenShiftedCarmichael
