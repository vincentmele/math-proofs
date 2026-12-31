/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246u_levels`, Prove2Me theorem 13b7a1e8-2cd6-5e22-8734-67f2fb1ce3c2
  https://prove2.me/theorems/13b7a1e8-2cd6-5e22-8734-67f2fb1ce3c2
Submission 7a6bb1d6-6a16-4d47-b468-dcf79534a7a1 by vincentmele,
  submitted 2026-12-30 02:29 UTC, accepted 2026-12-30 02:33 UTC.
Statement by vincentmele, published 2026-12-30 02:14 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 02:33 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246u_levels`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

/-!
# The exponents of the application of Lemma 2 at `d̃ = 2pd`, `x̃ = x/(2p)`

With `δ' = δ − 2ι − 7ι²` and `ε' = ι(1 + 2ι)`, for `p ∈ (x^ι, x^{5ι/4}]` and `d ≤ x^{δ−4ι}`: `2pd ≤ x̃^{δ'}`,
`x̃^{δ' + 2(1+ι)ε'} ≤ x^δ`, `x^ι < x̃^{ε'}`, and `log x̃` is large. Each inequality is linear in `log x` once
`log p ∈ (ι log x, (5ι/4) log x]` and `log d ≤ (δ − 4ι) log x` are used.
-/

set_option maxHeartbeats 1000000 in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246u_levels (ι δ : ℝ) (hι : 0 < ι) (hι' : ι ≤ 1 / 100) (hδ : 4 * ι < δ) (hδ' : δ ≤ 1 / 5) (M X₀ : ℝ) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ x : ℝ, 1 < x → L₀ ≤ Real.log x → ∀ d p : ℕ, 1 ≤ d → (d : ℝ) ≤ x ^ (δ - 4 * ι) →
      x ^ ι < (p : ℝ) → (p : ℝ) ≤ x ^ (5 * ι / 4) →
      ((2 * p * d : ℕ) : ℝ) ≤ (x / (2 * p)) ^ (δ - 2 * ι - 7 * ι ^ 2) ∧
      (x / (2 * p)) ^ ((δ - 2 * ι - 7 * ι ^ 2) + 2 * (1 + ι) * (ι * (1 + 2 * ι))) ≤ x ^ δ ∧
      x ^ ι < (x / (2 * p)) ^ (ι * (1 + 2 * ι)) ∧ M ≤ Real.log (x / (2 * p)) ∧ X₀ ≤ x / (2 * p) ∧
      Real.log (x / (2 * p)) ≤ Real.log x ∧ 0 < Real.log (x / (2 * p)) := by
  have hA := abs_nonneg M
  have hB := abs_nonneg (Real.log (max X₀ 1))
  have h8 : 0 < 8 / ι := by positivity
  refine ⟨8 / ι + 2 * |M| + 2 * |Real.log (max X₀ 1)| + 4, by linarith, ?_⟩
  intro x hx1 hL d p hd1 hdx hpx hpX
  set L := Real.log x with hLdef
  have hx0 : 0 < x := by linarith
  have hl2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hl20 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hιL : 8 ≤ ι * L := by
    have : 8 / ι ≤ L := by linarith
    rw [div_le_iff₀ hι] at this; linarith
  have hL1 : 4 ≤ L := by linarith
  have hxι : 0 < x ^ ι := Real.rpow_pos_of_pos hx0 _
  have hp0 : (0 : ℝ) < p := lt_trans hxι hpx
  have hlogp1 : ι * L < Real.log p := by
    have := Real.log_lt_log hxι hpx; rwa [Real.log_rpow hx0] at this
  have hlogp2 : Real.log p ≤ 5 * ι / 4 * L := by
    have := Real.log_le_log hp0 hpX; rwa [Real.log_rpow hx0] at this
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hlogd1 : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd1)
  have hlogd2 : Real.log d ≤ (δ - 4 * ι) * L := by
    have := Real.log_le_log hd0 hdx; rwa [Real.log_rpow hx0] at this
  set xt := x / (2 * p) with hxt
  have hxt0 : 0 < xt := by positivity
  have hlogxt : Real.log xt = L - Real.log 2 - Real.log p := by
    rw [hxt, Real.log_div hx0.ne' (by positivity), Real.log_mul (by norm_num) hp0.ne']; ring
  set δ' := δ - 2 * ι - 7 * ι ^ 2 with hδ'def
  set ε' := ι * (1 + 2 * ι) with hε'def
  have hδ'pos : 0 < δ' := by nlinarith
  have hε'pos : 0 < ε' := by positivity
  have hlxt_lo : (1 - 5 * ι / 4) * L - Real.log 2 ≤ Real.log xt := by rw [hlogxt]; linarith
  have hlxt_hi : Real.log xt ≤ (1 - ι) * L := by rw [hlogxt]; linarith
  have hlxt_half : L / 2 - 1 ≤ Real.log xt := by
    have : (1 - 5 * ι / 4) * L ≥ L / 2 := by nlinarith
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by linarith⟩
  · -- `2pd ≤ x̃^{δ'}`
    have hm1 : ι / 4 ≤ δ' * (1 - 5 * ι / 4) - δ + 11 * ι / 4 := by rw [hδ'def]; nlinarith
    have hm1L : ι / 4 * L ≤ (δ' * (1 - 5 * ι / 4) - δ + 11 * ι / 4) * L :=
      mul_le_mul_of_nonneg_right hm1 (by linarith)
    have hlhs : Real.log ((2 * p * d : ℕ) : ℝ) = Real.log 2 + Real.log p + Real.log d := by
      push_cast
      rw [Real.log_mul (by positivity) hd0.ne', Real.log_mul (by norm_num) hp0.ne']
    have hδ'1 : δ' ≤ 1 / 5 := by rw [hδ'def]; nlinarith
    have key : Real.log ((2 * p * d : ℕ) : ℝ) ≤ δ' * Real.log xt := by
      rw [hlhs]
      have h1 : δ' * ((1 - 5 * ι / 4) * L - Real.log 2) ≤ δ' * Real.log xt :=
        mul_le_mul_of_nonneg_left hlxt_lo hδ'pos.le
      nlinarith
    have h2pd : (0 : ℝ) < ((2 * p * d : ℕ) : ℝ) := by
      push_cast; exact mul_pos (mul_pos two_pos hp0) hd0
    rw [← Real.log_le_log_iff h2pd (by positivity), Real.log_rpow hxt0]
    exact key
  · -- `x̃^{E} ≤ x^δ`
    have hE : (δ' + 2 * (1 + ι) * ε') = δ - ι ^ 2 + 4 * ι ^ 3 := by rw [hδ'def, hε'def]; ring
    have hι2 : ι ^ 2 ≤ ι / 100 := by
      have := mul_le_mul_of_nonneg_left hι' hι.le
      rw [sq]; linarith
    have hι3 : 0 ≤ ι ^ 3 := by positivity
    have hEpos : 0 < δ - ι ^ 2 + 4 * ι ^ 3 := by linarith
    have hE1 : (δ - ι ^ 2 + 4 * ι ^ 3) * (1 - ι) ≤ δ := by
      have expand : (δ - ι ^ 2 + 4 * ι ^ 3) * (1 - ι) = δ - ι ^ 2 + 5 * ι ^ 3 - ι * δ - 4 * ι ^ 4 := by ring
      have h1 : 5 * ι ^ 3 ≤ ι ^ 2 := by
        have := mul_le_mul_of_nonneg_left hι' (sq_nonneg ι)
        rw [show ι ^ 3 = ι ^ 2 * ι by ring]; linarith
      have h2 : 0 ≤ ι * δ := mul_nonneg hι.le (by linarith)
      have h3 : 0 ≤ ι ^ 4 := by positivity
      rw [expand]; linarith only [h1, h2, h3]
    rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hxt0 _) (Real.rpow_pos_of_pos hx0 _),
      Real.log_rpow hxt0, Real.log_rpow hx0, hE]
    calc (δ - ι ^ 2 + 4 * ι ^ 3) * Real.log xt ≤ (δ - ι ^ 2 + 4 * ι ^ 3) * ((1 - ι) * L) :=
          mul_le_mul_of_nonneg_left hlxt_hi hEpos.le
      _ = (δ - ι ^ 2 + 4 * ι ^ 3) * (1 - ι) * L := by ring
      _ ≤ δ * L := mul_le_mul_of_nonneg_right hE1 (by linarith)
  · -- `x^ι < x̃^{ε'}`
    have hm2 : ι ^ 2 / 2 ≤ ε' * (1 - 5 * ι / 4) - ι := by rw [hε'def]; nlinarith
    have hε'2 : ε' ≤ 2 * ι := by rw [hε'def]; nlinarith
    rw [← Real.log_lt_log_iff hxι (by positivity), Real.log_rpow hx0, Real.log_rpow hxt0]
    have h1 : ε' * ((1 - 5 * ι / 4) * L - Real.log 2) ≤ ε' * Real.log xt :=
      mul_le_mul_of_nonneg_left hlxt_lo hε'pos.le
    have h2 : ι ^ 2 / 2 * L ≤ (ε' * (1 - 5 * ι / 4) - ι) * L := mul_le_mul_of_nonneg_right hm2 (by linarith)
    have h3 : 4 * ι ≤ ι ^ 2 / 2 * L := by nlinarith
    nlinarith
  · have : |M| ≤ L / 2 - 1 := by linarith
    have := le_abs_self M; linarith
  · have h1 : Real.log (max X₀ 1) ≤ Real.log xt := by
      have := le_abs_self (Real.log (max X₀ 1)); linarith
    have h2 : max X₀ 1 ≤ xt := (Real.log_le_log_iff (by positivity) hxt0).1 h1
    exact le_trans (le_max_left _ _) h2
  · linarith
