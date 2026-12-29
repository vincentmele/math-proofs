/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TGRZ_TG17b_Zeta3`, Prove2Me definition 53b6c720-d6f8-5d4e-9be3-34423f53e8e4
  https://prove2.me/api/v1/definitions/53b6c720-d6f8-5d4e-9be3-34423f53e8e4
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By Barry_Wu, published 2026-12-11 11:49 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-11 11:49 UTC.)
Mechanical edits: this comment, and the renames of `zeta_three_halves_eq`, `zeta_three_halves_nonneg`, `rpow_three_halves` listed in
  `lean/vendor/CHANGES-FROM-PROVE2ME.md`. Otherwise the bundle, byte for byte.
-/
import Mathlib
open MeasureTheory
open scoped BigOperators Classical

namespace TernaryGoldbach.MinorArcs

open Real Finset

noncomputable def zeta3 : ℝ := 1.27 * (riemannZeta (3 / 2)).re ^ 3

theorem zeta_three_halves_eq_vendored_Def_TGRZ_TG17b_Zeta3 :
    (riemannZeta (3 / 2)).re = ∑' n : ℕ, 1 / (n : ℝ) ^ (3 / 2 : ℝ) := by
  rw [zeta_eq_tsum_one_div_nat_cpow (by norm_num)]
  have : ∑' n : ℕ, 1 / (n : ℂ) ^ (3 / 2 : ℂ) = ((∑' n : ℕ, 1 / (n : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    push_cast
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_ofNat 3, ← Complex.ofReal_ofNat 2,
      ← Complex.ofReal_div, ← Complex.ofReal_cpow (Nat.cast_nonneg n)]
  rw [this, Complex.ofReal_re]

theorem zeta_three_halves_nonneg_vendored_Def_TGRZ_TG17b_Zeta3 : 0 ≤ (riemannZeta (3 / 2)).re := by
  rw [zeta_three_halves_eq_vendored_Def_TGRZ_TG17b_Zeta3]; exact tsum_nonneg fun n => by positivity

theorem rpow_three_halves_vendored_Def_TGRZ_TG17b_Zeta3 (d : ℝ) (hd : 0 ≤ d) : d ^ (3 / 2 : ℝ) = d * √d := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, sqrt_eq_rpow]
  rcases hd.eq_or_lt with rfl | hd
  · rw [zero_rpow (by norm_num)]; simp
  rw [rpow_add hd, rpow_one]

theorem rpow_neg_three_halves_le {n : ℝ} (hn : 2 ≤ n) :
    1 / n ^ (3 / 2 : ℝ) ≤ 2 / √(n - 1) - 2 / √n := by
  rw [rpow_three_halves_vendored_Def_TGRZ_TG17b_Zeta3 n (by linarith)]
  have ha : 0 < √(n - 1) := Real.sqrt_pos.2 (by linarith)
  have hb : 0 < √n := Real.sqrt_pos.2 (by linarith)
  have hab : √(n - 1) ≤ √n := Real.sqrt_le_sqrt (by linarith)
  have ha2 : √(n - 1) ^ 2 = n - 1 := Real.sq_sqrt (by linarith)
  have hb2 : √n ^ 2 = n := Real.sq_sqrt (by linarith)
  rw [div_sub_div _ _ ha.ne' hb.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  have hn' : n * √n = √n ^ 3 := by rw [pow_succ, hb2]
  rw [hn']
  -- `√(n-1)√n ≤ 2√n³ (√n - √(n-1))`, i.e. `√(n-1)√n (√n + √(n-1)) ≤ 2 √n³`.
  have key : √(n - 1) * √n * (√n + √(n - 1)) ≤ 2 * √n ^ 3 := by nlinarith
  have hdiff : (√n - √(n - 1)) * (√n + √(n - 1)) = 1 := by nlinarith
  nlinarith [mul_pos ha hb]

theorem zeta_three_halves_le : (riemannZeta (3 / 2)).re ≤ 2.77 := by
  rw [zeta_three_halves_eq_vendored_Def_TGRZ_TG17b_Zeta3]
  set f : ℕ → ℝ := fun n => 1 / (n : ℝ) ^ (3 / 2 : ℝ)
  have hf0 : ∀ n, 0 ≤ f n := fun n => by simp only [f]; positivity
  have h2 : f 2 = 1 / (2 * √2) := by
    simp only [f]; push_cast; rw [rpow_three_halves_vendored_Def_TGRZ_TG17b_Zeta3 2 (by norm_num)]
  have hs2 : √2 < 1.4143 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs2' : 1.4142 < √2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  -- `∑_{n < N} f n + 2/√(N-1) ≤ 1 + f 2 + √2` for `N ≥ 3`.
  have key : ∀ N : ℕ, 3 ≤ N → ∑ n ∈ range N, f n + 2 / √((N : ℝ) - 1) ≤ 1 + f 2 + √2 := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base =>
      simp only [sum_range_succ, sum_range_zero, f]
      norm_num
    | succ N hN ih =>
      rw [sum_range_succ]
      have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
      have := rpow_neg_three_halves_le hN2
      push_cast
      have e : ((N : ℝ) + 1 - 1) = N := by ring
      rw [e]
      simp only [f] at this ih ⊢
      linarith
  have hbound : ∀ N, ∑ n ∈ range N, f n ≤ 1 + f 2 + √2 := by
    intro N
    rcases lt_or_ge N 3 with h | h
    · refine (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 h.le) fun n _ _ => hf0 n).trans ?_
      simp only [sum_range_succ, sum_range_zero, f]; norm_num
    · have := key N h
      have : 0 ≤ 2 / √((N : ℝ) - 1) := by positivity
      linarith
  refine (Real.tsum_le_of_sum_range_le hf0 hbound).trans ?_
  rw [h2]
  have : 1 / (2 * √2) ≤ 0.3536 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  linarith

theorem zeta3_le : zeta3 ≤ 27 := by
  unfold zeta3
  have h0 := zeta_three_halves_nonneg_vendored_Def_TGRZ_TG17b_Zeta3
  have h1 := zeta_three_halves_le
  have : (riemannZeta (3 / 2)).re ^ 3 ≤ 2.77 ^ 3 := pow_le_pow_left₀ h0 h1 3
  norm_num at this ⊢
  linarith

end TernaryGoldbach.MinorArcs
