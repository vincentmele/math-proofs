/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246f_sizes_cfg`, Prove2Me theorem 746c6c93-13bf-5b24-b539-a3249e61281e
  https://prove2.me/theorems/746c6c93-13bf-5b24-b539-a3249e61281e
Submission e80013c0-663f-415b-8bb5-19ee1b895ea2 by vincentmele,
  submitted 2026-12-30 05:33 UTC, accepted 2026-12-30 05:35 UTC.
Statement by vincentmele, published 2026-12-30 05:02 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 05:35 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246f_sizes_cfg`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import Theorems.Thm_LarsenShiftedCarmichael_p246f_sizes_y
import Theorems.Thm_LarsenShiftedCarmichael_p246f_sizes_lam
import Theorems.Thm_LarsenShiftedCarmichael_p246f_sizes_j
/-! Assembly: the three children `p246f_sizes_y` (conclusions in `y` only), `p246f_sizes_lam` (conditions on
`λ, L, C` other than `j`) and `p246f_sizes_j` (the choice of `j`, fed with `x ^ (1/200) ≤ C` from
`p246f_sizes_lam`) each give a threshold; their maximum works for all conclusions. -/

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246f_sizes_cfg (ι : ℝ) (hι : 0 < ι) (hι' : ι ≤ 1 / 1000) (ℓ₀ n Hmax l₀ B₀ : ℕ) (c X₀ : ℝ)
    (hc : 0 < c) (hℓ₀ : 0 < ℓ₀) (hn : 200 ≤ n) :
    ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ (w : ℕ) (t x : ℝ),
      w = ⌊y ^ (1 / 6 - 2 * ι + ι * (1 / 18 - 3 * ι))⌋₊ → t = y ^ w → x = t ^ (1 / (1 / 5 - 5 * ι)) →
      16 ≤ y ∧ y ≤ x ∧ 8 ≤ x ∧ X₀ ≤ x ∧ (B₀ : ℝ) < x ∧ (ℓ₀ : ℝ) < y ^ ((1 : ℝ) / 6 - ι) ∧
      Real.sqrt y ≤ y / (2 ^ 6 * Real.log y ^ 10) ∧
      x + 1 < Real.sqrt y ^ w * (x / Real.log x ^ 3) ∧
      (((⌊y⌋₊ ^ w * ⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ x ^ (2 : ℝ)) ∧
      (∀ K₁c K₂c : ℝ, c * x / (Real.log x * Real.log (Real.log x)) ≤ K₁c →
        c * x / (Real.log x * Real.log (Real.log x)) ≤ K₂c →
        K₁c * (2 * x / Real.log x ^ 2 + (1 + 2 ^ ((2 * n + 1 : ℝ) / ι)) * ℓ₀ * x /
            (Real.log x * Real.log (Real.log x) ^ 2)) +
          K₂c * (2 * x / Real.log x ^ 2 + (1 + 2 ^ ((2 * n + 1 : ℝ) / ι)) * ℓ₀ * x /
            (Real.log x * Real.log (Real.log x) ^ 2)) < K₁c * K₂c) ∧
      ∀ (lam L Cc : ℕ), y ^ (1 / 6 - 2 * ι) / (7 * Real.log y ^ 20) ≤ Real.log lam →
        Real.log lam ≤ Real.log 2 + 30 * y ^ (1 / 6 - 2 * ι) * Real.log y →
        Real.log (L : ℝ) ≤ y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι)) → 1 ≤ L →
        ((y ^ (1 / 6 - 2 * ι + (1 / 18 - 3 * ι)) / Real.log y ^ 21) / w) ^ w ≤ (Cc : ℝ) * (Real.log x * Real.log (Real.log x)) →
        2 ≤ lam ∧ ((lam * ℓ₀ : ℕ) : ℝ) * (2 + Real.log ((L * ℓ₀ : ℕ) : ℝ)) ≤ (lam : ℝ) ^ 2 ∧
        ⌈((lam ^ 10 : ℕ) : ℝ) / 2⌉₊ + lam ^ 2 ≤ lam ^ 10 ∧ l₀ ≤ lam ∧
        Real.log (L : ℝ) ≤ (lam : ℝ) / (4 * ℓ₀) ∧ lam ^ 10 ≤ Cc ∧ x ^ ((1 : ℝ) / 200) ≤ (Cc : ℝ) ∧
        Hmax ^ 2 * (lam ^ 10) ^ 4 < Cc ∧ n ≤ Cc ∧ x ≤ (Cc.choose n : ℝ) ∧
        ∃ j : ℕ, 1 ≤ j ∧ 4 * j ≤ (lam ^ 10) ^ 2 ∧ (((⌊y⌋₊ ^ w * ⌊x⌋₊ + 1) ^ (⌈((lam ^ 10 : ℕ) : ℝ) / 2⌉₊ + lam ^ 2) : ℕ) : ℝ) ^ 4 ≤ (x ^ ι / 2) ^ j ∧
          32 * ((j : ℝ) * Real.log x ^ 3 * ((j * ⌊1 / ι⌋₊ + 1 : ℕ) : ℝ) ^ ⌊1 / ι⌋₊) ^ j < (((⌊y⌋₊ ^ w * ⌊x⌋₊ + 1) ^ (⌈((lam ^ 10 : ℕ) : ℝ) / 2⌉₊ + lam ^ 2) : ℕ) : ℝ) ^ 2 ∧
          16 * (2 * (j : ℝ) * Real.log x ^ 3 * ((j * ⌊1 / ι⌋₊ + 1 : ℕ) : ℝ) ^ ⌊1 / ι⌋₊) ^ j <
            ((Cc : ℝ) / (lam ^ 10 : ℕ)) ^ ⌈((lam ^ 10 : ℕ) : ℝ) / 2⌉₊ := by
  obtain ⟨y₁, h₁⟩ := LarsenShiftedCarmichael.p246f_sizes_y ι hι hι' ℓ₀ n B₀ c X₀ hc
  obtain ⟨y₂, h₂⟩ := LarsenShiftedCarmichael.p246f_sizes_lam ι hι hι' ℓ₀ n Hmax l₀ hℓ₀ hn
  obtain ⟨y₃, h₃⟩ := LarsenShiftedCarmichael.p246f_sizes_j ι hι hι'
  refine ⟨max y₁ (max y₂ y₃), fun y hy w t x hw ht hx => ?_⟩
  have hy₁ : y₁ ≤ y := le_trans (le_max_left _ _) hy
  have hy₂ : y₂ ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hy
  have hy₃ : y₃ ≤ y := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hy
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h₁ y hy₁ w t x hw ht hx
  refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, fun lam L Cc e1 e2 e3 e4 e5 => ?_⟩
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := h₂ y hy₂ w t x hw ht hx lam L Cc e1 e2 e3 e4 e5
  exact ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, h₃ y hy₃ w t x hw ht hx lam Cc e1 e2 b7⟩
