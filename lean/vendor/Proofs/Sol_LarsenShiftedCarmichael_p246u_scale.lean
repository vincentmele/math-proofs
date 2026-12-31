/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246u_scale`, Prove2Me theorem d264856e-2f84-5a74-90d2-5780e625c930
  https://prove2.me/theorems/d264856e-2f84-5a74-90d2-5780e625c930
Submission d2417e7e-5989-4f92-b80e-dd3d0dd5d331 by vincentmele,
  submitted 2026-12-30 02:35 UTC, accepted 2026-12-30 02:37 UTC.
Statement by vincentmele, published 2026-12-30 02:14 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 02:37 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246u_scale`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

/-!
# The parametrization `w = ⌊y^{θ+ιρ}⌋`, `t = y^w`, `x = t^{1/(δ−4ι)}` for large `y`

`log x = w log y/(δ − 4ι)` with `w ≍ y^{θ+ιρ}`. Each listed fact holds once `y` is large: `x` is large, `log x ≤ y^γ` for
any `γ > θ + ιρ`, `y ≤ x^{ι/2}`, `t = x^{δ−4ι}`, `log x ≤ 2^w` (as `log y ≤ w/(θ+ιρ)` and `w³ ≤ 2^w`),
`2 log log x ≤ c log² x`, and `C y^θ · 2/y^{θ(1+ι)} = 2C y^{−θι} ≤ η`.
-/

set_option maxHeartbeats 4000000 in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246u_scale (ι δ ρ : ℝ) (hι : 0 < ι) (hι' : ι ≤ 1 / 100) (hδ : 4 * ι < δ) (hδ' : δ ≤ 1 / 5 - ι)
    (hρ : 0 < ρ) (hρ' : ρ < 1 / 6 - 2 * ι) (X₀ η C c : ℝ) (hη : 0 < η) (hc : 0 < c) (γ : ℝ)
    (hγ : 1 / 6 - 2 * ι + ι * ρ < γ) :
    ∃ y₁ : ℝ, 1 ≤ y₁ ∧ ∀ y : ℝ, y₁ ≤ y → ∀ (w : ℕ) (t x : ℝ),
      w = ⌊y ^ (1 / 6 - 2 * ι + ι * ρ)⌋₊ → t = y ^ w → x = t ^ (1 / (δ - 4 * ι)) →
      1 ≤ w ∧ (w : ℝ) ≤ y ^ ((1 : ℝ) / 4) ∧ X₀ ≤ x ∧ 1 < x ∧ Real.exp 1 ≤ Real.log x ∧
      Real.log x ≤ y ^ γ ∧ y ≤ x ^ (ι / 2) ∧ t = x ^ (δ - 4 * ι) ∧ Real.log x ≤ 2 ^ w ∧
      2 * Real.log (Real.log x) ≤ c * Real.log x ^ 2 ∧
      C * y ^ (1 / 6 - 2 * ι) * (2 / y ^ ((1 / 6 - 2 * ι) * (1 + ι))) ≤ η ∧
      2 ≤ y ^ ((1 / 6 - 2 * ι) * (1 + ι)) := by
  set θ := 1 / 6 - 2 * ι with hθ
  set e := θ + ι * ρ with he
  set D := δ - 4 * ι with hD
  set κ := (γ - e) / 2 with hκ
  have hθpos : 0 < θ := by rw [hθ]; linarith
  have hepos : 0 < e := by rw [he]; positivity
  have he4 : e < 1 / 4 := by
    have : ι * ρ < ι * θ := mul_lt_mul_of_pos_left hρ' hι
    rw [he]; nlinarith
  have hDpos : 0 < D := by rw [hD]; linarith
  have hD1 : D ≤ 1 := by rw [hD]; linarith
  have hκpos : 0 < κ := by rw [hκ]; linarith
  set K := max (max 200 (1 / (e * D))) (4 * D / ι) with hK
  have hK200 : 200 ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
  set M := max (Real.log (max X₀ 1)) (max (Real.exp 1) (2 / c)) + 1 with hM
  have hM1 : 1 ≤ M := by
    have : 0 ≤ max (Real.exp 1) (2 / c) := le_trans (Real.exp_pos 1).le (le_max_left _ _)
    have : max (Real.exp 1) (2 / c) ≤ max (Real.log (max X₀ 1)) (max (Real.exp 1) (2 / c)) := le_max_right _ _
    rw [hM]; linarith
  set Ccl := max C 0 with hCcl
  -- the threshold
  refine ⟨max (max (Real.exp M) ((2 * K + 2) ^ (1 / e))) (max ((1 / (κ * D) + 1) ^ (1 / κ))
    (max ((2 * Ccl / η + 2) ^ (1 / (θ * ι))) (2 ^ (1 / (θ * (1 + ι)))))), ?_, ?_⟩
  · exact le_trans (by linarith [Real.add_one_le_exp M]) (le_trans (le_max_left _ _) (le_max_left _ _))
  intro y hy w t x hw ht hx
  have hyM : Real.exp M ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hy
  have hyK : (2 * K + 2) ^ (1 / e) ≤ y := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hy
  have hyκ : (1 / (κ * D) + 1) ^ (1 / κ) ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hy
  have hyC : (2 * Ccl / η + 2) ^ (1 / (θ * ι)) ≤ y :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hy
  have hy2 : (2 : ℝ) ^ (1 / (θ * (1 + ι))) ≤ y :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hy
  have hy1 : 1 ≤ y := le_trans (by linarith [Real.add_one_le_exp M]) hyM
  have hy0 : 0 < y := by linarith
  -- a helper: `A^{1/b} ≤ y` gives `A ≤ y^b`
  have hpow : ∀ A b : ℝ, 0 < A → 0 < b → A ^ (1 / b) ≤ y → A ≤ y ^ b := by
    intro A b hA hb h
    have := Real.rpow_le_rpow (by positivity) h hb.le
    rwa [← Real.rpow_mul hA.le, one_div, inv_mul_cancel₀ hb.ne', Real.rpow_one] at this
  have hlogy : M ≤ Real.log y := by
    have := Real.log_le_log (Real.exp_pos _) hyM; rwa [Real.log_exp] at this
  have hlogy0 : 0 < Real.log y := by linarith
  -- `w`
  have hv : 2 * K + 2 ≤ y ^ e := hpow _ _ (by positivity) hepos hyK
  have hwv : (w : ℝ) ≤ y ^ e := by rw [hw]; exact Nat.floor_le (by positivity)
  have hvw : y ^ e < w + 1 := by rw [hw]; exact Nat.lt_floor_add_one _
  have hwK : K ≤ (w : ℝ) := by linarith
  have hw200 : (200 : ℝ) ≤ w := le_trans hK200 hwK
  have hw1 : 1 ≤ w := by have : (1 : ℝ) ≤ w := by linarith
                         exact_mod_cast this
  have hw4 : (w : ℝ) ≤ y ^ ((1 : ℝ) / 4) :=
    le_trans hwv (Real.rpow_le_rpow_of_exponent_le hy1 he4.le)
  -- `t` and `x`
  have ht0 : 0 < t := by rw [ht]; positivity
  have hx0 : 0 < x := by rw [hx]; exact Real.rpow_pos_of_pos ht0 _
  have hlogt : Real.log t = w * Real.log y := by rw [ht, Real.log_pow]
  have hL : Real.log x = w * Real.log y / D := by
    rw [hx, Real.log_rpow ht0, hlogt]; ring
  have hLge : (w : ℝ) * Real.log y ≤ Real.log x := by
    rw [hL, le_div_iff₀ hDpos]
    exact mul_le_of_le_one_right (mul_nonneg (by positivity) hlogy0.le) hD1
  have hw1R : (1 : ℝ) ≤ w := by exact_mod_cast hw1
  have hLM : M ≤ Real.log x :=
    le_trans hlogy (le_trans (le_mul_of_one_le_left hlogy0.le hw1R) hLge)
  have htx : t = x ^ (δ - 4 * ι) := by
    rw [hx, ← Real.rpow_mul ht0.le, ← hD, one_div, inv_mul_cancel₀ hDpos.ne', Real.rpow_one]
  have hMX : Real.log (max X₀ 1) + 1 ≤ M := by
    rw [hM]; have := le_max_left (Real.log (max X₀ 1)) (max (Real.exp 1) (2 / c)); linarith
  have hMe : Real.exp 1 + 1 ≤ M := by
    rw [hM]; have := le_max_right (Real.log (max X₀ 1)) (max (Real.exp 1) (2 / c))
    have := le_max_left (Real.exp 1) (2 / c); linarith
  have hMc : 2 / c + 1 ≤ M := by
    rw [hM]; have := le_max_right (Real.log (max X₀ 1)) (max (Real.exp 1) (2 / c))
    have := le_max_right (Real.exp 1) (2 / c); linarith
  refine ⟨hw1, hw4, ?_, ?_, by linarith, ?_, ?_, htx, ?_, ?_, ?_, ?_⟩
  · -- `X₀ ≤ x`
    have h1 : Real.log (max X₀ 1) ≤ Real.log x := by linarith
    have h2 := (Real.log_le_log_iff (by positivity) hx0).1 h1
    exact le_trans (le_max_left _ _) h2
  · -- `1 < x`
    have : 0 < Real.log x := by linarith
    exact (Real.log_pos_iff hx0.le).1 this
  · -- `log x ≤ y^γ`
    have hk1 : 1 / (κ * D) + 1 ≤ y ^ κ := hpow _ _ (by positivity) hκpos hyκ
    have hlog : Real.log y ≤ y ^ κ / κ := Real.log_le_rpow_div hy0.le hκpos
    have hγeq : y ^ γ = y ^ e * (y ^ κ * y ^ κ) := by
      rw [← Real.rpow_add hy0, ← Real.rpow_add hy0]; congr 1; rw [hκ]; ring
    rw [hL, hγeq, div_le_iff₀ hDpos]
    have hyk0 : 0 < y ^ κ := Real.rpow_pos_of_pos hy0 _
    have h1 : Real.log y ≤ D * (y ^ κ * y ^ κ) := by
      have h2 : y ^ κ / κ ≤ D * (y ^ κ * y ^ κ) := by
        rw [div_le_iff₀ hκpos]
        have h3 : 1 / (κ * D) ≤ y ^ κ := by linarith
        rw [div_le_iff₀ (by positivity)] at h3
        calc y ^ κ = y ^ κ * 1 := by ring
          _ ≤ y ^ κ * (y ^ κ * (κ * D)) := mul_le_mul_of_nonneg_left h3 hyk0.le
          _ = D * (y ^ κ * y ^ κ) * κ := by ring
      linarith
    calc (w : ℝ) * Real.log y ≤ y ^ e * (D * (y ^ κ * y ^ κ)) :=
          mul_le_mul hwv h1 hlogy0.le (by positivity)
      _ = _ := by ring
  · -- `y ≤ x^{ι/2}`
    rw [← Real.log_le_log_iff hy0 (Real.rpow_pos_of_pos hx0 _), Real.log_rpow hx0, hL]
    have hwD : 4 * D / ι ≤ w := le_trans (le_max_right _ _) hwK
    rw [div_le_iff₀ hι] at hwD
    have : Real.log y * (2 * D) ≤ ι * w * Real.log y := by
      calc Real.log y * (2 * D) ≤ Real.log y * (4 * D) := mul_le_mul_of_nonneg_left (by linarith) hlogy0.le
        _ ≤ Real.log y * (w * ι) := mul_le_mul_of_nonneg_left hwD hlogy0.le
        _ = ι * w * Real.log y := by ring
    rw [show ι / 2 * (w * Real.log y / D) = ι * w * Real.log y / (2 * D) by ring, le_div_iff₀ (by positivity)]
    linarith
  · -- `log x ≤ 2^w`
    have hlogw : Real.log y < w / e := by
      have h1 : e * Real.log y < Real.log (w + 1) := by
        rw [← Real.log_rpow hy0]; exact Real.log_lt_log (by positivity) hvw
      have h2 : Real.log ((w : ℝ) + 1) ≤ w := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < w + 1 by positivity); linarith
      rw [lt_div_iff₀ hepos]; linarith
    have hwed : 1 / (e * D) ≤ w := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hwK
    have hL2 : Real.log x ≤ (w : ℝ) ^ 3 := by
      rw [hL, div_le_iff₀ hDpos]
      have h1 : (w : ℝ) * Real.log y ≤ w * (w / e) := mul_le_mul_of_nonneg_left hlogw.le (by positivity)
      have h2 : w / e ≤ (w : ℝ) * w * D := by
        rw [div_le_iff₀ hepos]
        rw [div_le_iff₀ (by positivity)] at hwed
        calc (w : ℝ) = w * 1 := by ring
          _ ≤ w * (w * (e * D)) := mul_le_mul_of_nonneg_left hwed (by positivity)
          _ = w * w * D * e := by ring
      calc (w : ℝ) * Real.log y ≤ w * (w / e) := h1
        _ ≤ w * (w * w * D) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (w : ℝ) ^ 3 * D := by ring
    have hw3 : (w : ℝ) ^ 3 ≤ 2 ^ w := by
      have hwpos : (0 : ℝ) < w := by linarith
      have h1 : Real.log w ≤ 2 * Real.sqrt w := by
        have h := Real.log_le_rpow_div hwpos.le (show (0 : ℝ) < 1 / 2 by norm_num)
        rw [← Real.sqrt_eq_rpow] at h; linarith
      have h2 : (14 : ℝ) ≤ Real.sqrt w := by
        rw [show (14 : ℝ) = Real.sqrt (14 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by linarith)
      have hsq : Real.sqrt w * Real.sqrt w = w := Real.mul_self_sqrt hwpos.le
      have hl2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
      have h3 : 3 * Real.log w ≤ w * Real.log 2 := by
        have h4 : 7 * Real.sqrt w ≤ w / 2 := by
          calc 7 * Real.sqrt w ≤ (Real.sqrt w / 2) * Real.sqrt w :=
                mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
            _ = w / 2 := by rw [div_mul_eq_mul_div, hsq]
        have h5 : (w : ℝ) / 2 ≤ w * Real.log 2 := by
          rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hl2.le hwpos.le
        linarith only [h1, h2, h4, h5]
      have e1 : (w : ℝ) ^ 3 = Real.exp (3 * Real.log w) := by
        rw [show 3 * Real.log w = Real.log ((w : ℝ) ^ 3) by rw [Real.log_pow]; norm_num,
          Real.exp_log (by positivity)]
      have e2 : (2 : ℝ) ^ w = Real.exp (w * Real.log 2) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]; ring_nf
      rw [e1, e2]; exact Real.exp_le_exp.2 h3
    linarith
  · -- `2 log log x ≤ c log² x`
    have hlx : 1 ≤ Real.log x := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h1 : Real.log (Real.log x) ≤ Real.log x := by
      have := Real.log_le_sub_one_of_pos (show 0 < Real.log x by linarith); linarith
    have h2 : 2 / c ≤ Real.log x := by linarith
    rw [div_le_iff₀ hc] at h2
    calc 2 * Real.log (Real.log x) ≤ 2 * Real.log x := by linarith
      _ ≤ (Real.log x * c) * Real.log x := mul_le_mul_of_nonneg_right h2 (by linarith)
      _ = c * Real.log x ^ 2 := by ring
  · -- the reciprocal sum of the odd primes of `φ(L)`
    have h1 : 2 * Ccl / η + 2 ≤ y ^ (θ * ι) := hpow _ _ (by positivity) (by positivity) hyC
    have hsplit : y ^ (θ * (1 + ι)) = y ^ θ * y ^ (θ * ι) := by rw [← Real.rpow_add hy0]; ring_nf
    have hyθ : 0 < y ^ θ := Real.rpow_pos_of_pos hy0 _
    have hyθι : 0 < y ^ (θ * ι) := Real.rpow_pos_of_pos hy0 _
    rw [hsplit]
    have hCle : C ≤ Ccl := le_max_left _ _
    have hCcl0 : 0 ≤ Ccl := le_max_right _ _
    calc C * y ^ θ * (2 / (y ^ θ * y ^ (θ * ι))) = C * 2 / y ^ (θ * ι) := by field_simp
      _ ≤ Ccl * 2 / y ^ (θ * ι) := by
          apply div_le_div_of_nonneg_right _ hyθι.le; linarith
      _ ≤ η := by
          rw [div_le_iff₀ hyθι]
          have : 2 * Ccl / η ≤ y ^ (θ * ι) := by linarith
          rw [div_le_iff₀ hη] at this
          linarith
  · exact hpow _ _ (by norm_num) (by positivity) hy2
