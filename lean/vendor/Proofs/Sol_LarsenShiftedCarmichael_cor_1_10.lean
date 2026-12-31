/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.cor_1_10`, Prove2Me theorem 2705a8da-5f5b-5b62-88ba-b9dbf265f3a2
  https://prove2.me/theorems/2705a8da-5f5b-5b62-88ba-b9dbf265f3a2
Submission 656c5f13-c0da-46d0-b84c-a11fd3849500 by vincentmele,
  submitted 2026-12-30 05:48 UTC, accepted 2026-12-30 11:02 UTC.
Statement by vincentmele, published 2026-12-29 18:29 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 11:02 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_cor_1_10`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import Theorems.Thm_LarsenShiftedCarmichael_thm_1_5
import Theorems.Thm_LarsenShiftedCarmichael_cor_1_10_from_prop1

open LarsenShiftedCarmichael

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_cor_1_10 :
    (∀ (m : ℕ), 0 < m → ∀ (r : ℤ), (∃ n₁ : ℕ, ABCarmichael.IsABCarmichael 1 1 n₁ ∧ (n₁ : ℤ) ≡ r [ZMOD m]) →
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
        x ^ ((1 : ℝ) / 108 - ε) < (carmichaelCountAP r m x : ℝ)) ∧
    (∀ (d n₁ : ℕ), 0 < d → ABCarmichael.IsABCarmichael 1 1 n₁ → d ∣ n₁ →
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
        x ^ ((1 : ℝ) / 108 - ε) < (carmichaelCountAP 0 d x : ℝ)) :=
  cor_1_10_from_prop1
    (fun m₀ hm₀ hodd hsq ℓ₀ hℓ₀ h4 q₀ hq₀ a₀ hcop h2 ε hε =>
      LarsenShiftedCarmichael.thm_1_5 m₀ hm₀ hodd hsq ℓ₀ hℓ₀ h4 q₀ hq₀ a₀ hcop h2 ε hε)
