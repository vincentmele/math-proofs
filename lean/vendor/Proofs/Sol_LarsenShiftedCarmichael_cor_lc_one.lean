/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.cor_lc_one`, Prove2Me theorem 78205dd0-8808-5555-afbc-ea83ff35d19d
  https://prove2.me/theorems/78205dd0-8808-5555-afbc-ea83ff35d19d
Submission 9ecda205-a354-47fc-9910-3eb33e825d99 by vincentmele,
  submitted 2026-12-30 19:40 UTC, accepted 2026-12-30 19:42 UTC.
Statement by vincentmele, published 2026-12-30 18:59 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 19:42 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_cor_lc_one`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelLC
import Theorems.Thm_LarsenShiftedCarmichael_cor_lc_one_from_seeds
import Theorems.Thm_LarsenShiftedCarmichael_prop_4_1_seeds

open LarsenShiftedCarmichael in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_cor_lc_one :
    (∀ (m : ℕ), 0 < m → ∀ (r : ℤ),
      (∃ n₁ : ℕ, ABCarmichael.IsABCarmichael (-1) (-1) n₁ ∧ (n₁ : ℤ) ≡ r [ZMOD m]) →
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
        x ^ ((1 : ℝ) / 108 - ε) < (lcCountAP r m x : ℝ)) ∧
    (∀ (d n₁ : ℕ), 0 < d → ABCarmichael.IsABCarmichael (-1) (-1) n₁ → d ∣ n₁ →
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
        x ^ ((1 : ℝ) / 108 - ε) < (lcCountAP 0 d x : ℝ)) :=
  cor_lc_one_from_seeds prop_4_1_seeds
