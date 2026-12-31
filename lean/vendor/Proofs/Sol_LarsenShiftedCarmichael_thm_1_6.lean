/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.thm_1_6`, Prove2Me theorem 8fff4ce1-6cb0-5d6c-adb9-f878cdffb2fe
  https://prove2.me/theorems/8fff4ce1-6cb0-5d6c-adb9-f878cdffb2fe
Submission cf66fa74-8a81-4ef8-82b3-1562ecf57558 by vincentmele,
  submitted 2026-12-28 01:40 UTC, accepted 2026-12-30 11:02 UTC.
Statement by vincentmele, published 2026-12-27 17:50 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 11:02 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_thm_1_6`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_thm_1_6_a_from_prop_4_1
import Theorems.Thm_LarsenShiftedCarmichael_thm_1_6_b_from_prop_4_1
import Theorems.Thm_LarsenShiftedCarmichael_prop_4_1_seeds

open LarsenShiftedCarmichael

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_thm_1_6 (m : ℕ) (hm : 1 ≤ m) (r : ℤ) (hr : Int.gcd r m = 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x ^ ((1 : ℝ) / 108 - ε) <
          ({n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ (n : ℤ) ≡ r [ZMOD m] ∧ (n : ℝ) ≤ x}.ncard : ℝ) ∧
        x ^ ((1 : ℝ) / 108 - ε) <
          ({n : ℕ | ABCarmichael.IsABCarmichael (-1) (-1) n ∧ (n : ℤ) ≡ r [ZMOD m] ∧ (n : ℝ) ≤ x}.ncard : ℝ) := by
  obtain ⟨x₁, h₁⟩ := thm_1_6_a_from_prop_4_1 prop_4_1_seeds m hm r hr ε hε
  obtain ⟨x₂, h₂⟩ := thm_1_6_b_from_prop_4_1 prop_4_1_seeds m hm r hr ε hε
  exact ⟨max x₁ x₂, fun x hx => ⟨h₁ x (le_of_max_le_left hx), h₂ x (le_of_max_le_right hx)⟩⟩
