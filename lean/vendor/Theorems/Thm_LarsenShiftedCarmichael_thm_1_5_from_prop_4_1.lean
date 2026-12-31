/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.thm_1_5_from_prop_4_1`, Prove2Me theorem b86a988c-b6b2-506f-a493-cc49f8b4249d
  https://prove2.me/theorems/b86a988c-b6b2-506f-a493-cc49f8b4249d
Statement by vincentmele, published 2026-12-27 19:17 UTC.
Proof used: accepted submission 5d4fae39-6d02-4e84-8773-ad86eb9bba18 by vincentmele,
  submitted 2026-12-28 01:26 UTC, accepted 2026-12-28 01:27 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_thm_1_5_from_prop_4_1.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 19:17 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_thm_1_5_from_prop_4_1`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_thm_1_5_from_prop_4_1

namespace LarsenShiftedCarmichael

theorem thm_1_5_from_prop_4_1 (hseed : SeedProperty (1 / 108)) (m₀ : ℕ) (hm₀ : 0 < m₀)
    (hodd : Odd m₀) (hsq : Squarefree m₀) (ℓ₀ : ℕ) (hℓ₀ : 0 < ℓ₀) (h4 : ¬ 4 ∣ ℓ₀) (q₀ : ℕ)
    (hq₀ : 0 < q₀) (a₀ : ℤ) (hcop : Int.gcd a₀ q₀ = 1) (h2 : Int.gcd (a₀ - 1) q₀ = 2) (ε : ℝ)
    (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x ^ ((1 : ℝ) / 108 - ε) <
        ({N : ℕ | Squarefree N ∧ (N : ℝ) ≤ x ∧ Nat.Coprime N (2 * m₀) ∧
          N.primeFactors.card ≡ 2 [MOD ℓ₀] ∧
          ∀ p ∈ N.primeFactors, (p : ℤ) ≡ a₀ [ZMOD q₀] ∧ ((p : ℤ) - 1) ∣ ((m₀ : ℤ) * N - 1)}.ncard : ℝ) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_thm_1_5_from_prop_4_1

end LarsenShiftedCarmichael
