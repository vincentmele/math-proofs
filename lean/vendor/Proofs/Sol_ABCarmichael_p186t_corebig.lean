/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichael.p186t_corebig`, Prove2Me theorem 4fd1f5a0-72f4-53ca-a1c9-d6af0f9df2e3
  https://prove2.me/theorems/4fd1f5a0-72f4-53ca-a1c9-d6af0f9df2e3
Submission 8774d338-97d4-4975-b3df-8dae024234d4 by vincentmele,
  submitted 2026-12-23 09:07 UTC, accepted 2026-12-23 09:09 UTC.
Statement by vincentmele, published 2026-12-23 09:04 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 09:09 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichael_p186t_corebig`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Theorems.Thm_Helfgott_sum_weighted_mu_sq_div_totient_book

namespace ABCarmichael

private lemma p186t_corebig_log180 : 5.19 ≤ Real.log 180 ∧ Real.log 180 ≤ 5.193 := by
  have h : Real.log 180 = 2 * Real.log 2 + 2 * Real.log 3 + Real.log 5 := by
    rw [show (180 : ℝ) = 2 ^ 2 * 3 ^ 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    push_cast; ring
  rw [h]
  have := Real.log_two_gt_d9; have := Real.log_two_lt_d9
  have := Real.log_three_gt_d9; have := Real.log_three_lt_d9
  have := Real.log_five_gt_d9; have := Real.log_five_lt_d9
  constructor <;> linarith

set_option maxHeartbeats 1000000 in
private lemma p186t_corebig_mono (s : ℝ) (hs : 180 ≤ s) :
    180 * (Real.log s) ^ 2 ≤ s * (Real.log 180) ^ 2 := by
  obtain ⟨h1, -⟩ := p186t_corebig_log180
  set l := Real.log 180
  set y := Real.log (s / 180) with hy
  have hlam : 1 ≤ s / 180 := by rw [le_div_iff₀ (by norm_num)]; linarith
  have hy0 : 0 ≤ y := Real.log_nonneg hlam
  have hls : Real.log s = l + y := by
    rw [hy, Real.log_div (by linarith) (by norm_num)]; ring
  have he : (y / 2 + 1) ^ 2 ≤ s / 180 := by
    have h2 := Real.add_one_le_exp (y / 2)
    have h3 : Real.exp (y / 2) ^ 2 = s / 180 := by
      rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (y / 2) = y by push_cast; ring, hy,
        Real.exp_log (by linarith)]
    nlinarith [Real.exp_pos (y / 2)]
  rw [hls]
  have hsl : s = 180 * (s / 180) := by field_simp
  have key : (l + y) ^ 2 ≤ (s / 180) * l ^ 2 := by
    have : l + y ≤ (y / 2 + 1) * l := by nlinarith
    have h0 : 0 ≤ l + y := by linarith
    calc (l + y) ^ 2 ≤ ((y / 2 + 1) * l) ^ 2 := by gcongr
      _ = (y / 2 + 1) ^ 2 * l ^ 2 := by ring
      _ ≤ (s / 180) * l ^ 2 := by gcongr
  calc 180 * (l + y) ^ 2 ≤ 180 * ((s / 180) * l ^ 2) := by gcongr
    _ = s * l ^ 2 := by field_simp

set_option maxHeartbeats 2000000 in
private theorem p186t_corebig (N : ℕ) (hN : 32400 ≤ N) :
    ∃ Q : ℝ, 1 ≤ Q ∧
      1 / (∑ d ∈ (Finset.Icc 1 ⌊Q⌋₊).filter Squarefree,
        1 / ((Nat.totient d : ℝ) * ((N : ℝ) + 3 / 2 * d * Q))) + Q / 3 + 3 ≤
      2 * ((N : ℝ) - 1) / Real.log ((N : ℝ) - 1) := by
  set x : ℝ := (N : ℝ) with hxdef
  have hx : 32400 ≤ x := by rw [hxdef]; exact_mod_cast hN
  set R : ℝ := Real.sqrt (2 * x / 3) with hRdef
  have hR2 : R ^ 2 = 2 * x / 3 := Real.sq_sqrt (by linarith)
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hR2' : 2 ≤ R := by nlinarith
  set s : ℝ := Real.sqrt x with hsdef
  have hs2 : s ^ 2 = x := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs180 : 180 ≤ s := by nlinarith
  have hRs : R ≤ 0.8165 * s := by nlinarith
  refine ⟨R, by linarith, ?_⟩
  -- the weighted sum
  set W : ℝ := ∑ r ∈ (Finset.Icc 1 ⌊R⌋₊).filter Squarefree, (1 + r / R)⁻¹ * (1 / Nat.totient r : ℝ)
    with hWdef
  have hW := Helfgott.sum_weighted_mu_sq_div_totient_book hR2'
  rw [← hWdef] at hW
  have hRpos : 0 < R := by linarith
  have hxR : x = 3 / 2 * R ^ 2 := by rw [hR2]; ring
  have hS : (∑ d ∈ (Finset.Icc 1 ⌊R⌋₊).filter Squarefree,
        1 / ((Nat.totient d : ℝ) * (x + 3 / 2 * d * R))) = W / x := by
    rw [hWdef, Finset.sum_div]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hphi : (0 : ℝ) < Nat.totient d := by exact_mod_cast Nat.totient_pos.mpr hd1
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    rw [hxR]
    first
    | (field_simp; ring)
    | field_simp
  rw [hS]
  -- logarithms
  have hlogR : Real.log R = (Real.log x + Real.log 2 - Real.log 3) / 2 := by
    rw [hRdef, Real.log_sqrt (by linarith), Real.log_div (by linarith) (by norm_num),
      Real.log_mul (by norm_num) (by linarith)]
    ring
  set L : ℝ := Real.log x with hLdef
  have hLs : L = 2 * Real.log s := by
    rw [hLdef, ← hs2, Real.log_pow]; push_cast; ring
  obtain ⟨hl180, hl180u⟩ := p186t_corebig_log180
  have hmono := p186t_corebig_mono s hs180
  have hls : Real.log 180 ≤ Real.log s := Real.log_le_log (by norm_num) hs180
  set l : ℝ := Real.log s with hldef
  have hl : 5.19 ≤ l := by linarith
  have hL10 : 10 ≤ L := by linarith
  have hl2 : l ^ 2 ≤ 0.14982 * s := by
    have h0 : 0 ≤ Real.log 180 := by linarith
    have : (Real.log 180) ^ 2 ≤ 26.9673 := by nlinarith
    have h4 : s * (Real.log 180) ^ 2 ≤ s * 26.9673 := mul_le_mul_of_nonneg_left this hs0
    nlinarith
  have hlog2 := Real.log_two_gt_d9
  have hlog3 := Real.log_three_lt_d9
  have hA : (L + 0.0958) / 2 ≤ W := by
    have : (L + 0.0958) / 2 ≤ Real.log R + 0.25068 := by rw [hlogR]; linarith
    linarith
  have hApos : 0 < (L + 0.0958) / 2 := by linarith
  have hWpos : 0 < W := by linarith
  have hxpos : 0 < x := by linarith
  -- 1 / (W / x) = x / W ≤ 2x/(L + 0.0958)
  have h1 : 1 / (W / x) ≤ 2 * x / (L + 0.0958) := by
    rw [one_div_div, div_le_div_iff₀ hWpos (by linarith)]
    nlinarith
  -- log (x - 1) ≤ L and positive
  have hlx1 : Real.log (x - 1) ≤ L := Real.log_le_log (by linarith) (by linarith)
  have hlx1pos : 0 < Real.log (x - 1) := Real.log_pos (by linarith)
  have h2 : 2 * (x - 1) / L ≤ 2 * (x - 1) / Real.log (x - 1) :=
    div_le_div_of_nonneg_left (by linarith) hlx1pos hlx1
  -- the core real inequality: 2x/(L+δ) + R/3 + 3 ≤ 2(x-1)/L
  have h3 : 2 * x / (L + 0.0958) + R / 3 + 3 ≤ 2 * (x - 1) / L := by
    have hLpos : 0 < L := by linarith
    have hL : L = 2 * l := hLs
    have hlL : l ≤ 0.0289 * s := by nlinarith
    have hP : L * (L + 0.0958) ≤ 0.605 * s := by rw [hL]; nlinarith
    have hR3 : R / 3 + 3 ≤ 0.27217 * s + 3 := by linarith
    have hprod := mul_le_mul hR3 hP (by positivity) (by positivity)
    have hxs : x = s ^ 2 := hs2.symm
    have key : (2 + (R / 3 + 3) * (L + 0.0958)) * L ≤ 2 * (x - 1) * 0.0958 := by
      have e : (2 + (R / 3 + 3) * (L + 0.0958)) * L = 2 * L + (R / 3 + 3) * (L * (L + 0.0958)) := by ring
      rw [e, hxs]
      nlinarith
    have hy : 2 * (x - 1) / L * L = 2 * (x - 1) := div_mul_cancel₀ _ (ne_of_gt hLpos)
    set y := 2 * (x - 1) / L with hydef
    have hyd : 2 + (R / 3 + 3) * (L + 0.0958) ≤ y * 0.0958 := by
      have : (2 + (R / 3 + 3) * (L + 0.0958)) * L ≤ (y * 0.0958) * L := by
        have : (y * 0.0958) * L = 2 * (x - 1) * 0.0958 := by rw [← hy]; ring
        linarith
      exact le_of_mul_le_mul_right this hLpos
    suffices h : 2 * x / (L + 0.0958) ≤ y - R / 3 - 3 by linarith
    rw [div_le_iff₀ (by linarith)]
    have e2 : (y - R / 3 - 3) * (L + 0.0958) - 2 * x =
        (y * 0.0958 - 2 - (R / 3 + 3) * (L + 0.0958)) + (y * L - 2 * (x - 1)) := by ring
    linarith
  calc 1 / (W / x) + R / 3 + 3 ≤ 2 * x / (L + 0.0958) + R / 3 + 3 := by linarith
    _ ≤ 2 * (x - 1) / L := h3
    _ ≤ 2 * (x - 1) / Real.log (x - 1) := h2

end ABCarmichael

theorem _root_.P2MRelease.sol_ABCarmichael_p186t_corebig (N : ℕ) (hN : 32400 ≤ N) :
    ∃ Q : ℝ, 1 ≤ Q ∧
      1 / (∑ d ∈ (Finset.Icc 1 ⌊Q⌋₊).filter Squarefree,
        1 / ((Nat.totient d : ℝ) * ((N : ℝ) + 3 / 2 * d * Q))) + Q / 3 + 3 ≤
      2 * ((N : ℝ) - 1) / Real.log ((N : ℝ) - 1) :=
  ABCarmichael.p186t_corebig N hN
