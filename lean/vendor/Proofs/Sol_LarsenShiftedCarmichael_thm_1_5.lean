/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.thm_1_5`, Prove2Me theorem 80c468ea-4ae5-5b02-b038-0c303a3b781f
  https://prove2.me/theorems/80c468ea-4ae5-5b02-b038-0c303a3b781f
Submission 81dcb74c-d920-4c0e-ab29-d414fc86828e by vincentmele,
  submitted 2026-12-28 01:35 UTC, accepted 2026-12-30 11:02 UTC.
Statement by vincentmele, published 2026-12-26 21:38 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 11:02 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_thm_1_5`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_thm_1_5_from_prop_4_1
import Theorems.Thm_LarsenShiftedCarmichael_prop_4_1_seeds

open LarsenShiftedCarmichael

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_thm_1_5 (m₀ : ℕ) (hm₀ : 0 < m₀) (hodd : Odd m₀) (hsq : Squarefree m₀)
    (ℓ₀ : ℕ) (hℓ₀ : 0 < ℓ₀) (h4 : ¬ 4 ∣ ℓ₀) (q₀ : ℕ) (hq₀ : 0 < q₀) (a₀ : ℤ)
    (hcop : Int.gcd a₀ q₀ = 1) (h2 : Int.gcd (a₀ - 1) q₀ = 2) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x ^ ((1 : ℝ) / 108 - ε) <
        ({N : ℕ | Squarefree N ∧ (N : ℝ) ≤ x ∧ Nat.Coprime N (2 * m₀) ∧
          N.primeFactors.card ≡ 2 [MOD ℓ₀] ∧
          ∀ p ∈ N.primeFactors, (p : ℤ) ≡ a₀ [ZMOD q₀] ∧ ((p : ℤ) - 1) ∣ ((m₀ : ℤ) * N - 1)}.ncard : ℝ) :=
  thm_1_5_from_prop_4_1 prop_4_1_seeds m₀ hm₀ hodd hsq ℓ₀ hℓ₀ h4 q₀ hq₀ a₀ hcop h2 ε hε
