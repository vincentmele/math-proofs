/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246u_divisors`, Prove2Me theorem cceada12-b5f4-5947-9582-8defce9a4da2
  https://prove2.me/theorems/cceada12-b5f4-5947-9582-8defce9a4da2
Statement by vincentmele, published 2026-12-30 02:14 UTC.
Proof used: accepted submission 612758a0-6c6a-4531-b292-a86eb73b7a3b by vincentmele,
  submitted 2026-12-30 02:33 UTC, accepted 2026-12-30 02:35 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246u_divisors.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 02:14 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246u_divisors`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246u_divisors

namespace LarsenShiftedCarmichael

theorem p246u_divisors (q₀ : ℕ) (hq₀ : 0 < q₀) :
    ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ (w : ℕ) (Q : Finset ℕ),
      (∀ q ∈ Q, q.Prime ∧ Real.sqrt y ≤ q ∧ (q : ℝ) ≤ y) → 1 ≤ w → (w : ℝ) ≤ y ^ ((1 : ℝ) / 4) →
      2 * w < Q.card →
      (2 : ℝ) ^ w ≤ (((Nat.divisors (∏ q ∈ Q, q)).filter fun d => d.primeFactors.card = w).card : ℝ) ∧
      ∀ d ∈ (Nat.divisors (∏ q ∈ Q, q)).filter (fun d => d.primeFactors.card = w),
        Odd d ∧ (d : ℝ) ≤ y ^ w ∧ d ≤ 2 * Nat.totient d ∧ Nat.Coprime d q₀ ∧ d.primeFactors ⊆ Q ∧
        ∀ d' ∈ (Nat.divisors (∏ q ∈ Q, q)).filter (fun d => d.primeFactors.card = w),
          ∏ p ∈ (d * d').primeFactors, (1 + 6 / (p : ℝ)) ≤ 3 := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246u_divisors

end LarsenShiftedCarmichael
