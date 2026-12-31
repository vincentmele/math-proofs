/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246i_kbound`, Prove2Me theorem 5334df60-dc61-5e68-bd57-954c7a890917
  https://prove2.me/theorems/5334df60-dc61-5e68-bd57-954c7a890917
Submission 5191d1c3-5419-4d80-a135-393376dcdba1 by vincentmele,
  submitted 2026-12-30 08:08 UTC, accepted 2026-12-30 11:02 UTC.
Statement by vincentmele, published 2026-12-30 07:35 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 11:02 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246i_kbound`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Theorems.Thm_LarsenShiftedCarmichael_p246i_koscmu
import Theorems.Thm_LarsenShiftedCarmichael_p246i_koscnu
import Theorems.Thm_LarsenShiftedCarmichael_p246i_kmu
import Theorems.Thm_LarsenShiftedCarmichael_p246i_knu

/-!
# Landau's bounds for the kernel and its `n`-th difference

`p246i_koscmu` and `p246i_koscnu` bound the oscillatory gamma integrals on `Re s = -1/2 - 1/2n` and
`Re s = 1/2 - 1/2n` uniformly by `A = (n+1)^{12(n+1)}`. `p246i_kmu` and `p246i_knu` turn these into
`|K(w)| ≤ (A/2π) D^{1+1/2n} w^{n-1/2-1/2n}` and `|Ξ_z K(w)| ≤ (A/2π)(n+1) z^n D^{1/2n} w^{1/2-1/2n}`.
Since `|Re| ≤ |·|`, `A/2π ≤ A ≤ (n+1)^{16(n+1)}` and `A (n+1) ≤ (n+1)^{16(n+1)}`, both bounds follow.
-/

open Complex NumberField NumberField.InfinitePlace

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246i_kbound (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : Module.finrank ℚ K = n)
    (hn2 : 2 ≤ n) (Kc : ℝ → ℂ)
    (hKc : ∀ w : ℝ, Kc w = ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ,
      (w : ℂ) ^ (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I + (n : ℂ)) *
        ((|(discr K : ℝ)| : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
        ((Complex.Gammaℝ (1 - (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ nrRealPlaces K *
            Complex.Gammaℂ (1 - (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ nrComplexPlaces K) /
          ((Complex.Gammaℝ (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ nrRealPlaces K *
              Complex.Gammaℂ (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ nrComplexPlaces K) *
            ∏ j ∈ Finset.range (n + 1), (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I + (j : ℂ))))) :
    (∀ w : ℝ, 0 < w → |(Kc w).re| ≤ ((n : ℝ) + 1) ^ (16 * ((n : ℝ) + 1)) *
        |(discr K : ℝ)| ^ (1 + 1 / (2 * (n : ℝ))) * w ^ ((n : ℝ) - 1 / 2 - 1 / (2 * (n : ℝ)))) ∧
    (∀ w z : ℝ, 0 < z → z ≤ w →
      |∑ l ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - l) * (n.choose l : ℝ) * (Kc (w + (l : ℝ) * z)).re| ≤
        ((n : ℝ) + 1) ^ (16 * ((n : ℝ) + 1)) * z ^ n * |(discr K : ℝ)| ^ (1 / (2 * (n : ℝ))) *
          w ^ (1 / 2 - 1 / (2 * (n : ℝ)))) := by
  have h1 := LarsenShiftedCarmichael.p246i_kmu K n hn hn2 _ (LarsenShiftedCarmichael.p246i_koscmu K n hn hn2)
    Kc hKc
  have h2 := LarsenShiftedCarmichael.p246i_knu K n hn hn2 _ (LarsenShiftedCarmichael.p246i_koscnu K n hn hn2)
    Kc hKc
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have hπ : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hA0 : 0 ≤ ((n : ℝ) + 1) ^ (12 * ((n : ℝ) + 1)) := by positivity
  have hAle : ((n : ℝ) + 1) ^ (12 * ((n : ℝ) + 1)) / (2 * Real.pi) ≤ ((n : ℝ) + 1) ^ (12 * ((n : ℝ) + 1)) :=
    div_le_self hA0 hπ
  have hmono : ((n : ℝ) + 1) ^ (12 * ((n : ℝ) + 1) + 1) ≤ ((n : ℝ) + 1) ^ (16 * ((n : ℝ) + 1)) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hAA : ((n : ℝ) + 1) ^ (12 * ((n : ℝ) + 1)) / (2 * Real.pi) ≤ ((n : ℝ) + 1) ^ (16 * ((n : ℝ) + 1)) := by
    refine hAle.trans (le_trans ?_ hmono)
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hAA' : ((n : ℝ) + 1) ^ (12 * ((n : ℝ) + 1)) / (2 * Real.pi) * ((n : ℝ) + 1) ≤
      ((n : ℝ) + 1) ^ (16 * ((n : ℝ) + 1)) := by
    refine le_trans ?_ hmono
    rw [Real.rpow_add (by linarith), Real.rpow_one]
    exact mul_le_mul_of_nonneg_right hAle (by linarith)
  constructor
  · intro w hw
    calc |(Kc w).re| ≤ ‖Kc w‖ := Complex.abs_re_le_norm _
      _ ≤ _ := h1 w hw
      _ ≤ _ := by gcongr
  · intro w z hz hzw
    have hw : 0 < w := lt_of_lt_of_le hz hzw
    have hre : ∑ l ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - l) * (n.choose l : ℝ) * (Kc (w + (l : ℝ) * z)).re =
        (∑ l ∈ Finset.range (n + 1), (((-1 : ℝ) ^ (n - l) * (n.choose l : ℝ) : ℝ) : ℂ) *
          Kc (w + (l : ℝ) * z)).re := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Complex.re_ofReal_mul]
    rw [hre]
    calc _ ≤ ‖∑ l ∈ Finset.range (n + 1), (((-1 : ℝ) ^ (n - l) * (n.choose l : ℝ) : ℝ) : ℂ) *
          Kc (w + (l : ℝ) * z)‖ := Complex.abs_re_le_norm _
      _ ≤ _ := h2 w z hz hzw
      _ ≤ _ := by gcongr
