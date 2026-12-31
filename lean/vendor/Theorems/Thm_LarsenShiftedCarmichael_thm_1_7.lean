/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.thm_1_7`, Prove2Me theorem e403ee1b-6151-5805-9a7b-eecd061ece7f
  https://prove2.me/theorems/e403ee1b-6151-5805-9a7b-eecd061ece7f
Statement by vincentmele, published 2026-12-29 18:22 UTC.
Proof used: accepted submission 963e68d7-086c-4d22-aec8-ea3ab6e5cbf3 by vincentmele,
  submitted 2026-12-30 05:51 UTC, accepted 2026-12-30 11:02 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_thm_1_7.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 18:22 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_thm_1_7`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_thm_1_7

namespace LarsenShiftedCarmichael

theorem thm_1_7 (m₀ : ℕ) (hm₀ : 0 < m₀) (hodd : Odd m₀) (hsq : Squarefree m₀)
    (ℓ₀ : ℕ) (hℓ₀ : 0 < ℓ₀) (q₀ : ℕ) (hq₀ : 0 < q₀) (a₀ : ℤ)
    (hcop : Int.gcd a₀ q₀ = 1) (h2 : Int.gcd (a₀ - 1) q₀ = 2) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x ^ ((1 : ℝ) / 108 - ε) <
        ({N : ℕ | Squarefree N ∧ (N : ℝ) ≤ x ∧ Nat.Coprime N (2 * m₀) ∧
          N.primeFactors.card ≡ 2 [MOD ℓ₀] ∧
          ∀ p ∈ N.primeFactors, (p : ℤ) ≡ a₀ [ZMOD q₀] ∧ ((p : ℤ) - 1) ∣ ((m₀ : ℤ) * N - 1)}.ncard : ℝ) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_thm_1_7

end LarsenShiftedCarmichael
