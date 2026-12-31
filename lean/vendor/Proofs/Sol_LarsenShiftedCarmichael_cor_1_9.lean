/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.cor_1_9`, Prove2Me theorem 0cb57657-4460-580f-b42b-2bae4e095496
  https://prove2.me/theorems/0cb57657-4460-580f-b42b-2bae4e095496
Submission d21885d4-843d-463e-9c63-4dd1ece067b7 by vincentmele,
  submitted 2026-12-30 05:46 UTC, accepted 2026-12-30 11:02 UTC.
Statement by vincentmele, published 2026-12-29 18:27 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 11:02 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_cor_1_9`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import Theorems.Thm_LarsenShiftedCarmichael_thm_1_8
import Theorems.Thm_LarsenShiftedCarmichael_erdos_coprime_products
import Theorems.Thm_LarsenShiftedCarmichael_cor_1_9_from_thm_1_8

open LarsenShiftedCarmichael

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_cor_1_9 :
    (∀ m : ℕ, 0 < m → Nat.Coprime m (2 * Nat.totient m) → ∀ ε : ℝ, 0 < ε →
      ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x ^ ((1 : ℝ) / 108 - ε) < (carmichaelCountAP 0 m x : ℝ)) ∧
    (∀ ε : ℝ, 0 < ε →
      {n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ (Nat.totient n : ℝ) / n < ε}.Infinite) :=
  cor_1_9_from_thm_1_8
    (fun m hm r hr ε hε => LarsenShiftedCarmichael.thm_1_8 m hm r hr ε hε)
    (fun ε hε => erdos_coprime_products ε hε)
