/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246o_riesz_bound`, Prove2Me theorem 07a337cc-b5f2-5dac-a709-52a66c2171e3
  https://prove2.me/theorems/07a337cc-b5f2-5dac-a709-52a66c2171e3
Submission f880e213-1521-402e-a437-dc904d1a26c9 by vincentmele,
  submitted 2026-12-30 04:50 UTC, accepted 2026-12-30 04:54 UTC.
Statement by vincentmele, published 2026-12-30 04:45 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 04:54 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246o_riesz_bound`;
  4 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Theorems.Thm_LarsenShiftedCarmichael_p246o_zeta_inv
import Theorems.Thm_LarsenShiftedCarmichael_p246o_perron
import Theorems.Thm_LarsenShiftedCarmichael_p246o_rect

/-!
# The Riesz mean of the Möbius function with the de la Vallée Poussin error term

`∑_{n ≤ x} μ(n)(x - n) = (x/2π) J`, `J = ∫ G(κ+it) dt`, `G(s) = x^s/(s(s+1)ζ(s))`, `κ = 1 + 1/log x`
(`p246o_perron`). Cut `J` at `|t| = T = exp((c/10)√log x)`: the tails are `≤ 2π x^κ κ/((κ-1) T)`.
Shift `[-T, T]` to `Re s = σ₁ = 1 - c/log(T+2)` (`p246o_rect`) and bound the three new sides by
`‖1/ζ‖ ≤ K(|t|+2)^{3/2}` (`p246o_zeta_inv`). Each piece is `≪ x exp(-(c/20)√log x)`.
-/

open Complex MeasureTheory Set

namespace P246oRiesz

private lemma inv_zeta_le {s : ℂ} (hs : 1 < s.re) : ‖(riemannZeta s)⁻¹‖ ≤ s.re / (s.re - 1) := by
  have h1 : (riemannZeta s)⁻¹ = LSeries (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s := by
    have := LSeries_one_mul_Lseries_moebius hs
    rw [LSeries_one_eq_riemannZeta hs] at this
    exact (eq_inv_of_mul_eq_one_right this).symm
  rw [h1]
  have hsum : Summable (fun n : ℕ => 1 / (n : ℝ) ^ s.re) := Real.summable_one_div_nat_rpow.mpr hs
  have hle : ∀ n : ℕ, ‖LSeries.term (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s n‖
      ≤ 1 / (n : ℝ) ^ s.re := by
    intro n
    rw [LSeries.norm_term_eq]
    split_ifs with h
    · positivity
    · have hn : (0 : ℝ) < (n : ℝ) ^ s.re := Real.rpow_pos_of_pos (by positivity) _
      gcongr
      rw [Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have hnorm : Summable (fun n => ‖LSeries.term (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s n‖) :=
    hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  have hσ0 : s.re ≠ 0 := by linarith
  calc ‖LSeries (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s‖
      ≤ ∑' n, ‖LSeries.term (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s n‖ :=
        norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ s.re := hnorm.tsum_le_tsum hle hsum
    _ = ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ s.re := by
        rw [hsum.tsum_eq_zero_add]
        simp [Real.zero_rpow hσ0]
    _ ≤ s.re / (s.re - 1) := by
        have h2 := ZetaAsymptotics.zeta_limit_aux1 hs
        have h3 : 0 ≤ ZetaAsymptotics.termTSum s.re :=
          tsum_nonneg fun n => ZetaAsymptotics.term_nonneg (n + 1) s.re
        have h4 : s.re / (s.re - 1) = 1 + 1 / (s.re - 1) := by
          field_simp [show s.re - 1 ≠ 0 by linarith]
          ring
        rw [h4]
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ s.re) h3]

private lemma norm_G (x : ℝ) (hx : 0 < x) (s : ℂ) :
    ‖(x : ℂ) ^ s / (s * (s + 1) * riemannZeta s)‖ =
      x ^ s.re * ‖(riemannZeta s)⁻¹‖ * (‖s‖ * ‖s + 1‖)⁻¹ := by
  rw [norm_div, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hx, norm_inv]
  ring

private lemma norm_ss1_ge {κ : ℝ} (hκ : 1 ≤ κ) (t : ℝ) :
    1 + t ^ 2 ≤ ‖(κ : ℂ) + t * I‖ * ‖(κ : ℂ) + t * I + 1‖ := by
  have e1 : ‖(κ : ℂ) + t * I‖ = √(κ ^ 2 + t ^ 2) := norm_add_mul_I κ t
  have e2 : ‖(κ : ℂ) + t * I + 1‖ = √((κ + 1) ^ 2 + t ^ 2) := by
    have : (κ : ℂ) + t * I + 1 = ((κ + 1 : ℝ) : ℂ) + t * I := by push_cast; ring
    rw [this, norm_add_mul_I]
  have h1 : √(1 + t ^ 2) ≤ √(κ ^ 2 + t ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have h2 : √(1 + t ^ 2) ≤ √((κ + 1) ^ 2 + t ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have h0 : 0 < √(1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsq : √(1 + t ^ 2) * √(1 + t ^ 2) = 1 + t ^ 2 := Real.mul_self_sqrt (by positivity)
  rw [e1, e2, ← hsq]
  exact mul_le_mul h1 h2 h0.le (le_trans h0.le h1)

/-- `∫ (T² + t²)⁻¹ dt = π / T`. -/
private lemma integral_inv_sq_add (T : ℝ) (hT : 0 < T) : ∫ t : ℝ, (T ^ 2 + t ^ 2)⁻¹ = Real.pi / T := by
  have h : ∀ t : ℝ, (T ^ 2 + t ^ 2)⁻¹ = (T ^ 2)⁻¹ * (1 + (t / T) ^ 2)⁻¹ := by
    intro t; field_simp
  simp_rw [h]
  rw [integral_const_mul, Measure.integral_comp_div (fun y : ℝ => (1 + y ^ 2)⁻¹) T,
    integral_univ_inv_one_add_sq, abs_of_pos hT, smul_eq_mul]
  field_simp

end P246oRiesz

set_option maxHeartbeats 1000000 in
open P246oRiesz in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246o_riesz_bound :
    ∃ B b : ℝ, 0 < B ∧ 0 < b ∧
      ∀ x : ℝ, 2 ≤ x →
        |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * (x - n)| ≤
          B * x ^ 2 * Real.exp (-b * Real.sqrt (Real.log x)) := by
  obtain ⟨c₀, K, hc₀, hK, hZ⟩ := LarsenShiftedCarmichael.p246o_zeta_inv
  set c : ℝ := min c₀ (1 / 4) with hc_def
  have hc : 0 < c := by positivity
  have hcc₀ : c ≤ c₀ := min_le_left _ _
  have hc4 : c ≤ 1 / 4 := min_le_right _ _
  set B' : ℝ := 36 * K + 36 * Real.exp 1 * K + 2 * Real.pi * Real.exp 1 * (800 / c ^ 2 + 1) with hB'
  have hB'pos : 0 < B' := by positivity
  refine ⟨B' / (2 * Real.pi), c / 20, by positivity, by positivity, ?_⟩
  intro x hx
  have hx0 : 0 < x := by linarith
  set L := Real.log x with hL_def
  set u := Real.sqrt L with hu_def
  set a : ℝ := c / 10 * u with ha_def
  set T := Real.exp a with hT_def
  set σ₁ : ℝ := 1 - c / Real.log (T + 2) with hσ₁_def
  set κ : ℝ := 1 + 1 / L with hκ_def
  clear_value L u a T σ₁ κ
  -- elementary facts
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlog2' : Real.log 2 < 0.6932 := by have := Real.log_two_lt_d9; linarith
  have hL2 : Real.log 2 ≤ L := by rw [hL_def]; exact Real.log_le_log (by norm_num) hx
  have hL0 : 0 < L := by linarith
  have hu2 : u ^ 2 = L := by rw [hu_def]; exact Real.sq_sqrt hL0.le
  have hu8 : (0.8 : ℝ) ≤ u := by
    rw [hu_def, show (0.8 : ℝ) = Real.sqrt (0.8 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hu0 : 0 ≤ u := by rw [hu_def]; exact Real.sqrt_nonneg _
  have hcu : 0 ≤ c * u := mul_nonneg hc.le hu0
  have ha0 : 0 ≤ a := by rw [ha_def]; exact mul_nonneg (by positivity) hu0
  have hT1 : 1 ≤ T := by rw [hT_def]; exact Real.one_le_exp ha0
  have hT0 : 0 < T := by linarith
  have hlogT : Real.log T = a := by rw [hT_def]; exact Real.log_exp a
  have hLT0 : 0 < Real.log (T + 2) := Real.log_pos (by linarith)
  have hLT1 : Real.log 2 ≤ Real.log (T + 2) := Real.log_le_log (by norm_num) (by linarith)
  have hLTu : Real.log (T + 2) ≤ 2 * u := by
    have h1 : Real.log (T + 2) ≤ Real.log (3 * T) := Real.log_le_log (by linarith) (by linarith)
    have h2 : Real.log (3 * T) = Real.log 3 + a := by
      rw [Real.log_mul (by norm_num) hT0.ne', hlogT]
    have h3 : Real.log 3 < 1.3864 := by
      have : Real.log 3 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      linarith
    have h5 : a ≤ u / 40 := by
      have := mul_le_mul_of_nonneg_right hc4 hu0
      rw [ha_def]; linarith
    linarith
  have hcLT : c / Real.log (T + 2) ≤ 0.37 := by
    rw [div_le_iff₀ hLT0]; linarith
  have hσ₁_half : 1 / 2 ≤ σ₁ := by rw [hσ₁_def]; linarith
  have hσ₁1 : σ₁ < 1 := by
    rw [hσ₁_def]; have : 0 < c / Real.log (T + 2) := div_pos hc hLT0; linarith
  have hκ1 : 1 < κ := by
    have : 0 < 1 / L := (by positivity)
    rw [hκ_def]; linarith
  have hκσ : κ - σ₁ ≤ 2 := by
    have : 1 / L ≤ 1.45 := by rw [div_le_iff₀ hL0]; linarith
    rw [hκ_def, hσ₁_def]; linarith
  have hσκ : σ₁ ≤ κ := by linarith
  have hxκ : x ^ κ = Real.exp 1 * x := by
    rw [hκ_def, Real.rpow_add hx0, Real.rpow_one, Real.rpow_def_of_pos hx0, ← hL_def,
      mul_one_div_cancel hL0.ne']
    ring
  have hκκ : κ / (κ - 1) = L + 1 := by
    rw [hκ_def]; field_simp; ring
  have hxσ : x ^ σ₁ ≤ x * Real.exp (-(c / 2) * u) := by
    rw [Real.rpow_def_of_pos hx0, ← hL_def]
    have h1 : c / 2 * u ≤ L * (c / Real.log (T + 2)) := by
      rw [mul_div_assoc', le_div_iff₀ hLT0]
      have hcu2 : 0 ≤ c / 2 * u := mul_nonneg (by positivity) hu0
      calc c / 2 * u * Real.log (T + 2) ≤ c / 2 * u * (2 * u) := mul_le_mul_of_nonneg_left hLTu hcu2
        _ = L * c := by rw [← hu2]; ring
    have h2 : L * σ₁ ≤ L + -(c / 2) * u := by
      have e : L * (1 - c / Real.log (T + 2)) = L - L * (c / Real.log (T + 2)) := by ring
      rw [hσ₁_def, e]; linarith
    calc Real.exp (L * σ₁) ≤ Real.exp (L + -(c / 2) * u) := Real.exp_le_exp.mpr h2
      _ = x * Real.exp (-(c / 2) * u) := by rw [Real.exp_add, hL_def, Real.exp_log hx0]
  have hT32 : (T + 2) ^ (3 / 2 : ℝ) ≤ 9 * Real.exp (3 / 2 * a) := by
    have h1 : (T + 2) ^ (3 / 2 : ℝ) ≤ (3 * T) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    have h2 : (3 * T) ^ (3 / 2 : ℝ) = 3 ^ (3 / 2 : ℝ) * Real.exp (3 / 2 * a) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hT0.le, hT_def, ← Real.exp_mul, mul_comm a]
    have h3 : (3 : ℝ) ^ (3 / 2 : ℝ) ≤ (3 : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h4 : (3 : ℝ) ^ (2 : ℝ) = 9 := by rw [Real.rpow_two]; norm_num
    rw [h2] at h1
    have : 0 < Real.exp (3 / 2 * a) := Real.exp_pos _
    calc (T + 2) ^ (3 / 2 : ℝ) ≤ 3 ^ (3 / 2 : ℝ) * Real.exp (3 / 2 * a) := h1
      _ ≤ 9 * Real.exp (3 / 2 * a) := mul_le_mul_of_nonneg_right (h4 ▸ h3) this.le
  -- the integrand
  set G : ℂ → ℂ := fun s => (x : ℂ) ^ s / (s * (s + 1) * riemannZeta s) with hG
  set g : ℝ → ℂ := fun t => G ((κ : ℂ) + t * I) with hg
  have hPer : (((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * (x - n) : ℝ)) : ℂ) =
      ((x / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, g t :=
    LarsenShiftedCarmichael.p246o_perron x κ hx0 hκ1
  set M : ℝ := x ^ κ * (κ / (κ - 1)) with hM
  have hMpos : 0 < M := by
    rw [hM]; have : 0 < κ / (κ - 1) := div_pos (by linarith) (by linarith)
    exact mul_pos (Real.rpow_pos_of_pos hx0 κ) this
  have hgle : ∀ t : ℝ, ‖g t‖ ≤ M * (1 + t ^ 2)⁻¹ := by
    intro t
    have hre : ((κ : ℂ) + t * I).re = κ := by simp
    simp only [hg, hG]
    rw [norm_G x hx0, hre]
    have h1 := inv_zeta_le (s := (κ : ℂ) + t * I) (by rw [hre]; exact hκ1)
    rw [hre] at h1
    have h2 := norm_ss1_ge hκ1.le t
    have h3 : (‖(κ : ℂ) + t * I‖ * ‖(κ : ℂ) + t * I + 1‖)⁻¹ ≤ (1 + t ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) h2
    rw [hM]
    have h4 : 0 ≤ x ^ κ := (Real.rpow_pos_of_pos hx0 κ).le
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 h4) h3 (by positivity) hMpos.le
  have hgcont : Continuous g := by
    have hS : Continuous fun t : ℝ => (κ : ℂ) + t * I := by fun_prop
    have hne : ∀ t : ℝ, ((κ : ℂ) + t * I) ≠ 1 := fun t h => by
      have := congrArg Complex.re h; simp at this; linarith
    have hζc : Continuous fun t : ℝ => riemannZeta ((κ : ℂ) + t * I) :=
      continuous_iff_continuousAt.mpr fun t =>
        ContinuousAt.comp (g := riemannZeta) (f := fun t : ℝ => (κ : ℂ) + t * I) (x := t)
          (differentiableAt_riemannZeta (hne t)).continuousAt hS.continuousAt
    have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
    simp only [hg, hG]
    refine (hS.const_cpow (Or.inl hx')).div ((hS.mul (hS.add continuous_const)).mul hζc) ?_
    intro t
    have hre : ((κ : ℂ) + t * I).re = κ := by simp
    refine mul_ne_zero (mul_ne_zero ?_ ?_) (riemannZeta_ne_zero_of_one_lt_re (by rw [hre]; exact hκ1))
    · intro h; have := congrArg Complex.re h; simp at this; linarith
    · intro h; have := congrArg Complex.re h; simp at this; linarith
  have hgint : Integrable g :=
    (integrable_inv_one_add_sq.const_mul M).mono' hgcont.aestronglyMeasurable
      (Filter.Eventually.of_forall hgle)
  -- tails
  have htail : ‖∫ t in (Ioc (-T) T)ᶜ, g t‖ ≤ 2 * Real.pi * M / T := by
    have hdom : ∀ t ∈ (Ioc (-T) T)ᶜ, ‖g t‖ ≤ 2 * M * (T ^ 2 + t ^ 2)⁻¹ := by
      intro t ht
      have hT2 : T ^ 2 ≤ t ^ 2 := by
        have ht' : ¬ (-T < t ∧ t ≤ T) := ht
        by_cases h1 : -T < t
        · have h2 : T < t := by
            by_contra h3; exact ht' ⟨h1, not_lt.mp h3⟩
          exact pow_le_pow_left₀ hT0.le h2.le 2
        · have h2 : T ≤ -t := by linarith [not_lt.mp h1]
          have := pow_le_pow_left₀ hT0.le h2 2
          rwa [neg_sq] at this
      have hTt : 0 < T ^ 2 + t ^ 2 := add_pos_of_pos_of_nonneg (pow_pos hT0 2) (sq_nonneg t)
      have hle : (1 + t ^ 2)⁻¹ ≤ 2 * (T ^ 2 + t ^ 2)⁻¹ := by
        rw [inv_le_comm₀ (by positivity) (mul_pos two_pos (inv_pos.mpr hTt))]
        have : (2 * (T ^ 2 + t ^ 2)⁻¹)⁻¹ = (T ^ 2 + t ^ 2) / 2 := by
          rw [mul_inv, inv_inv]; ring
        rw [this]; linarith
      calc ‖g t‖ ≤ M * (1 + t ^ 2)⁻¹ := hgle t
        _ ≤ M * (2 * (T ^ 2 + t ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hle hMpos.le
        _ = 2 * M * (T ^ 2 + t ^ 2)⁻¹ := by ring
    have hint2 : Integrable (fun t : ℝ => 2 * M * (T ^ 2 + t ^ 2)⁻¹) := by
      have : (fun t : ℝ => 2 * M * (T ^ 2 + t ^ 2)⁻¹) =
          fun t => (2 * M * (T ^ 2)⁻¹) * (1 + (t / T) ^ 2)⁻¹ := by
        funext t
        have hTne : T ≠ 0 := hT0.ne'
        have e : T ^ 2 * (1 + (t / T) ^ 2) = T ^ 2 + t ^ 2 := by field_simp
        rw [mul_assoc (2 * M), ← mul_inv, e]
      rw [this]
      exact (integrable_inv_one_add_sq.comp_div hT0.ne').const_mul _
    calc ‖∫ t in (Ioc (-T) T)ᶜ, g t‖ ≤ ∫ t in (Ioc (-T) T)ᶜ, ‖g t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in (Ioc (-T) T)ᶜ, 2 * M * (T ^ 2 + t ^ 2)⁻¹ :=
          setIntegral_mono_on hgint.norm.integrableOn hint2.integrableOn measurableSet_Ioc.compl hdom
      _ ≤ ∫ t, 2 * M * (T ^ 2 + t ^ 2)⁻¹ :=
          setIntegral_le_integral hint2 (Filter.Eventually.of_forall fun t =>
            mul_nonneg (by linarith [hMpos]) (inv_nonneg.mpr (by positivity)))
      _ = 2 * Real.pi * M / T := by
          rw [integral_const_mul, integral_inv_sq_add T hT0]; ring
  -- the shifted contour
  have hzf : ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ κ → |s.im| ≤ T → s ≠ 1 → riemannZeta s ≠ 0 := by
    intro s h1 _ h3 h4
    refine (hZ s h4 ?_).1
    have : c₀ / Real.log (T + 2) ≤ c₀ / Real.log (|s.im| + 2) := by
      apply div_le_div_of_nonneg_left hc₀.le (Real.log_pos (by linarith [abs_nonneg s.im]))
      exact Real.log_le_log (by linarith [abs_nonneg s.im]) (by linarith)
    have : c / Real.log (T + 2) ≤ c₀ / Real.log (T + 2) :=
      div_le_div_of_nonneg_right hcc₀ hLT0.le
    rw [hσ₁_def] at h1; linarith
  have hRect := LarsenShiftedCarmichael.p246o_rect x σ₁ κ T hx0 (by linarith) hσ₁1 hκ1 hT0 hzf
  obtain ⟨RR, hRR⟩ : ∃ z : ℂ, (∫ t in (-T)..T, G ((κ : ℂ) + t * I)) = z := ⟨_, rfl⟩
  obtain ⟨LL, hLL⟩ : ∃ z : ℂ, (∫ t in (-T)..T, G ((σ₁ : ℂ) + t * I)) = z := ⟨_, rfl⟩
  obtain ⟨TP, hTP⟩ : ∃ z : ℂ, (∫ v in σ₁..κ, G ((v : ℂ) + T * I)) = z := ⟨_, rfl⟩
  obtain ⟨BT, hBT⟩ : ∃ z : ℂ, (∫ v in σ₁..κ, G ((v : ℂ) - T * I)) = z := ⟨_, rfl⟩
  have hRect' : I * RR - I * LL = TP - BT := by
    have h : I * (∫ t in (-T)..T, G ((κ : ℂ) + t * I)) - I * (∫ t in (-T)..T, G ((σ₁ : ℂ) + t * I)) =
        (∫ v in σ₁..κ, G ((v : ℂ) + T * I)) - (∫ v in σ₁..κ, G ((v : ℂ) - T * I)) := hRect
    rw [hRR, hLL, hTP, hBT] at h
    exact h
  have hRle : ‖RR‖ ≤ ‖LL‖ + ‖TP‖ + ‖BT‖ := by
    have h1 : I * RR = I * LL + (TP - BT) := by rw [← hRect']; ring
    have h2 : ‖RR‖ = ‖I * RR‖ := by rw [norm_mul, Complex.norm_I, one_mul]
    rw [h2, h1]
    calc ‖I * LL + (TP - BT)‖ ≤ ‖I * LL‖ + ‖TP - BT‖ := norm_add_le _ _
      _ ≤ ‖I * LL‖ + (‖TP‖ + ‖BT‖) := by gcongr; exact norm_sub_le _ _
      _ = ‖LL‖ + ‖TP‖ + ‖BT‖ := by rw [norm_mul, Complex.norm_I, one_mul]; ring
  -- the zeta bound on the new sides
  have hZb : ∀ s : ℂ, σ₁ ≤ s.re → |s.im| ≤ T → s ≠ 1 →
      ‖(riemannZeta s)⁻¹‖ ≤ K * (T + 2) ^ (3 / 2 : ℝ) := by
    intro s h1 h2 h3
    have hreg : 1 - c₀ / Real.log (|s.im| + 2) ≤ s.re := by
      have : c₀ / Real.log (T + 2) ≤ c₀ / Real.log (|s.im| + 2) := by
        apply div_le_div_of_nonneg_left hc₀.le (Real.log_pos (by linarith [abs_nonneg s.im]))
        exact Real.log_le_log (by linarith [abs_nonneg s.im]) (by linarith)
      have : c / Real.log (T + 2) ≤ c₀ / Real.log (T + 2) :=
        div_le_div_of_nonneg_right hcc₀ hLT0.le
      rw [hσ₁_def] at h1; linarith
    refine le_trans (hZ s h3 hreg).2 (mul_le_mul_of_nonneg_left ?_ hK.le)
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have hLfle : ‖LL‖ ≤ 2 * K * (T + 2) ^ (3 / 2 : ℝ) * x ^ σ₁ * |T - -T| := by
    rw [← hLL]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    have ht' : |t| ≤ T := by
      rw [Set.uIoc_of_le (by linarith)] at ht; exact abs_le.mpr ⟨ht.1.le, ht.2⟩
    have hre : ((σ₁ : ℂ) + t * I).re = σ₁ := by simp
    have him : ((σ₁ : ℂ) + t * I).im = t := by simp
    have hne : ((σ₁ : ℂ) + t * I) ≠ 1 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    rw [norm_G x hx0, hre]
    have hz := hZb _ (by rw [hre]) (by rw [him]; exact ht') hne
    have hden : 1 / 2 ≤ ‖(σ₁ : ℂ) + t * I‖ * ‖(σ₁ : ℂ) + t * I + 1‖ := by
      have e1 : σ₁ ≤ ‖(σ₁ : ℂ) + t * I‖ := by
        have := Complex.abs_re_le_norm ((σ₁ : ℂ) + t * I); rw [hre, abs_of_pos (by linarith)] at this
        exact this
      have e2 : 1 ≤ ‖(σ₁ : ℂ) + t * I + 1‖ := by
        have := Complex.abs_re_le_norm ((σ₁ : ℂ) + t * I + 1)
        have hre1 : ((σ₁ : ℂ) + t * I + 1).re = σ₁ + 1 := by simp
        rw [hre1, abs_of_pos (by linarith)] at this; linarith
      calc (1 : ℝ) / 2 = 1 / 2 * 1 := by ring
        _ ≤ ‖(σ₁ : ℂ) + t * I‖ * ‖(σ₁ : ℂ) + t * I + 1‖ :=
          mul_le_mul (by linarith) e2 (by norm_num) (norm_nonneg _)
    have hinv : (‖(σ₁ : ℂ) + t * I‖ * ‖(σ₁ : ℂ) + t * I + 1‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have h0 : 0 ≤ x ^ σ₁ := (Real.rpow_pos_of_pos hx0 σ₁).le
    calc _ ≤ x ^ σ₁ * (K * (T + 2) ^ (3 / 2 : ℝ)) * 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hz h0) hinv (by positivity)
            (mul_nonneg h0 (mul_nonneg hK.le (Real.rpow_nonneg (by linarith) _)))
      _ = 2 * K * (T + 2) ^ (3 / 2 : ℝ) * x ^ σ₁ := by ring
  have hHor : ∀ τ : ℝ, |τ| = T → ∀ v ∈ Set.uIoc σ₁ κ,
      ‖G ((v : ℂ) + τ * I)‖ ≤ x ^ κ * K * (T + 2) ^ (3 / 2 : ℝ) / T ^ 2 := by
    intro τ hτ v hv
    rw [Set.uIoc_of_le hσκ] at hv
    have hre : ((v : ℂ) + τ * I).re = v := by simp
    have him : ((v : ℂ) + τ * I).im = τ := by simp
    have hne : ((v : ℂ) + τ * I) ≠ 1 := fun h => by
      have := congrArg Complex.im h; simp at this; rw [this, abs_zero] at hτ; linarith
    simp only [hG]
    rw [norm_G x hx0, hre]
    have hz := hZb _ (by rw [hre]; exact hv.1.le) (by rw [him, hτ]) hne
    have e1 : T ≤ ‖(v : ℂ) + τ * I‖ := by
      have := Complex.abs_im_le_norm ((v : ℂ) + τ * I); rw [him, hτ] at this; exact this
    have e2 : T ≤ ‖(v : ℂ) + τ * I + 1‖ := by
      have := Complex.abs_im_le_norm ((v : ℂ) + τ * I + 1)
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, Complex.one_im] at this
      rw [show 0 + (τ * 1 + 0 * 0) + 0 = τ by ring, hτ] at this; exact this
    have hinv : (‖(v : ℂ) + τ * I‖ * ‖(v : ℂ) + τ * I + 1‖)⁻¹ ≤ (T ^ 2)⁻¹ := by
      apply inv_anti₀ (pow_pos hT0 2); rw [sq]; exact mul_le_mul e1 e2 hT0.le (by linarith)
    have hxv : x ^ v ≤ x ^ κ := Real.rpow_le_rpow_of_exponent_le (by linarith) hv.2
    calc x ^ v * ‖(riemannZeta ((v : ℂ) + τ * I))⁻¹‖ * (‖(v : ℂ) + τ * I‖ * ‖(v : ℂ) + τ * I + 1‖)⁻¹
        ≤ x ^ κ * (K * (T + 2) ^ (3 / 2 : ℝ)) * (T ^ 2)⁻¹ :=
          mul_le_mul (mul_le_mul hxv hz (norm_nonneg _) (Real.rpow_pos_of_pos hx0 κ).le) hinv
            (by positivity)
            (mul_nonneg (Real.rpow_pos_of_pos hx0 κ).le (mul_nonneg hK.le (Real.rpow_nonneg (by linarith) _)))
      _ = x ^ κ * K * (T + 2) ^ (3 / 2 : ℝ) / T ^ 2 := by ring
  have hTple : ‖TP‖ ≤ x ^ κ * K * (T + 2) ^ (3 / 2 : ℝ) / T ^ 2 * |κ - σ₁| := by
    rw [← hTP]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun v hv =>
      hHor T (abs_of_pos hT0) v hv
  have hBtle : ‖BT‖ ≤ x ^ κ * K * (T + 2) ^ (3 / 2 : ℝ) / T ^ 2 * |κ - σ₁| := by
    rw [← hBT]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => ?_
    have := hHor (-T) (by rw [abs_neg, abs_of_pos hT0]) v hv
    have e : (v : ℂ) - T * I = (v : ℂ) + ((-T : ℝ) : ℂ) * I := by push_cast; ring
    simp only [hG] at this ⊢
    rw [e]; exact this
  -- split `J`
  have hsplit : ∫ t : ℝ, g t = RR + ∫ t in (Ioc (-T) T)ᶜ, g t := by
    rw [← integral_add_compl measurableSet_Ioc hgint, ← hRR, intervalIntegral.integral_of_le (by linarith)]
  have hJ : ‖∫ t : ℝ, g t‖ ≤
      2 * K * (T + 2) ^ (3 / 2 : ℝ) * x ^ σ₁ * (2 * T) +
        2 * (x ^ κ * K * (T + 2) ^ (3 / 2 : ℝ) / T ^ 2 * 2) + 2 * Real.pi * M / T := by
    rw [hsplit]
    have e1 : |T - -T| = 2 * T := by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring
    have e2 : |κ - σ₁| ≤ 2 := by rw [abs_of_nonneg (by linarith)]; exact hκσ
    have hc1 : 0 ≤ x ^ κ * K * (T + 2) ^ (3 / 2 : ℝ) / T ^ 2 :=
      div_nonneg (mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos hx0 κ).le hK.le)
        (Real.rpow_nonneg (by linarith) _)) (by positivity)
    rw [e1] at hLfle
    calc ‖RR + ∫ t in (Ioc (-T) T)ᶜ, g t‖ ≤ ‖RR‖ + ‖∫ t in (Ioc (-T) T)ᶜ, g t‖ := norm_add_le _ _
      _ ≤ (‖LL‖ + ‖TP‖ + ‖BT‖) + 2 * Real.pi * M / T := add_le_add hRle htail
      _ ≤ _ := by
          have h1 := le_trans hTple (mul_le_mul_of_nonneg_left e2 hc1)
          have h2 := le_trans hBtle (mul_le_mul_of_nonneg_left e2 hc1)
          linarith
  -- the three pieces
  have hE : ∀ y z : ℝ, Real.exp y * Real.exp z = Real.exp (y + z) := fun y z => (Real.exp_add y z).symm
  have hfin_exp : Real.exp (-(c / 4) * u) ≤ Real.exp (-(c / 20) * u) :=
    Real.exp_le_exp.mpr (by linarith [hcu])
  have hA1 : 0 ≤ (T + 2) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hA2 : 0 ≤ x ^ σ₁ := (Real.rpow_pos_of_pos hx0 σ₁).le
  have he1 : 0 < Real.exp (3 / 2 * a) := Real.exp_pos _
  have he2 : 0 < Real.exp (-(c / 2) * u) := Real.exp_pos _
  have hP1 : 2 * K * (T + 2) ^ (3 / 2 : ℝ) * x ^ σ₁ * (2 * T) ≤
      36 * K * x * Real.exp (-(c / 20) * u) := by
    have hprod : (T + 2) ^ (3 / 2 : ℝ) * x ^ σ₁ ≤ (9 * Real.exp (3 / 2 * a)) * (x * Real.exp (-(c / 2) * u)) :=
      mul_le_mul hT32 hxσ hA2 (by positivity)
    have h4KT : 0 ≤ 4 * K * T := by positivity
    have hexp : Real.exp (3 / 2 * a) * Real.exp (-(c / 2) * u) * T = Real.exp (-(c / 4) * u) := by
      rw [hT_def, hE, hE, ha_def]; congr 1; ring
    calc 2 * K * (T + 2) ^ (3 / 2 : ℝ) * x ^ σ₁ * (2 * T)
        = (4 * K * T) * ((T + 2) ^ (3 / 2 : ℝ) * x ^ σ₁) := by ring
      _ ≤ (4 * K * T) * ((9 * Real.exp (3 / 2 * a)) * (x * Real.exp (-(c / 2) * u))) :=
          mul_le_mul_of_nonneg_left hprod h4KT
      _ = 36 * K * x * (Real.exp (3 / 2 * a) * Real.exp (-(c / 2) * u) * T) := by ring
      _ = 36 * K * x * Real.exp (-(c / 4) * u) := by rw [hexp]
      _ ≤ 36 * K * x * Real.exp (-(c / 20) * u) :=
          mul_le_mul_of_nonneg_left hfin_exp (by positivity)
  have hP2 : 2 * (x ^ κ * K * (T + 2) ^ (3 / 2 : ℝ) / T ^ 2 * 2) ≤
      36 * Real.exp 1 * K * x * Real.exp (-(c / 20) * u) := by
    have hT2pos : 0 < T ^ 2 := pow_pos hT0 2
    have hexp : Real.exp (3 / 2 * a) / T ^ 2 = Real.exp (-(c / 20) * u) := by
      rw [div_eq_iff hT2pos.ne', hT_def, ← Real.exp_nat_mul, hE, ha_def]
      congr 1; push_cast; ring
    have hcoef : 0 ≤ 4 * Real.exp 1 * x * K / T ^ 2 := by positivity
    calc 2 * (x ^ κ * K * (T + 2) ^ (3 / 2 : ℝ) / T ^ 2 * 2)
        = (4 * Real.exp 1 * x * K / T ^ 2) * (T + 2) ^ (3 / 2 : ℝ) := by rw [hxκ]; ring
      _ ≤ (4 * Real.exp 1 * x * K / T ^ 2) * (9 * Real.exp (3 / 2 * a)) :=
          mul_le_mul_of_nonneg_left hT32 hcoef
      _ = 36 * Real.exp 1 * K * x * (Real.exp (3 / 2 * a) / T ^ 2) := by ring
      _ = 36 * Real.exp 1 * K * x * Real.exp (-(c / 20) * u) := by rw [hexp]
  have hP3 : 2 * Real.pi * M / T ≤
      2 * Real.pi * Real.exp 1 * (800 / c ^ 2 + 1) * x * Real.exp (-(c / 20) * u) := by
    set v : ℝ := c / 20 * u with hv_def
    have hv0 : 0 ≤ v := mul_nonneg (by positivity) hu0
    have hEv : 0 < Real.exp v := Real.exp_pos _
    have hq0 := Real.quadratic_le_exp_of_nonneg hv0
    have hv2 : v ^ 2 ≤ 2 * Real.exp v := by linarith
    have hu2v : u ^ 2 = 400 / c ^ 2 * v ^ 2 := by
      rw [hv_def]; field_simp; ring
    have hq : u ^ 2 ≤ 800 / c ^ 2 * Real.exp v := by
      rw [hu2v]
      have h400 : 0 ≤ 400 / c ^ 2 := by positivity
      calc 400 / c ^ 2 * v ^ 2 ≤ 400 / c ^ 2 * (2 * Real.exp v) := mul_le_mul_of_nonneg_left hv2 h400
        _ = 800 / c ^ 2 * Real.exp v := by ring
    have h1v : 1 ≤ Real.exp v := Real.one_le_exp hv0
    have key : u ^ 2 + 1 ≤ (800 / c ^ 2 + 1) * Real.exp v := by
      calc u ^ 2 + 1 ≤ 800 / c ^ 2 * Real.exp v + Real.exp v := add_le_add hq h1v
        _ = (800 / c ^ 2 + 1) * Real.exp v := by ring
    have hT' : T = Real.exp v * Real.exp v := by
      rw [hT_def, hE, ha_def, hv_def]; congr 1; ring
    have hEm : Real.exp (-(c / 20) * u) = (Real.exp v)⁻¹ := by
      rw [← Real.exp_neg, hv_def]; congr 1; ring
    have hML : M = Real.exp 1 * x * (u ^ 2 + 1) := by rw [hM, hxκ, hκκ, hu2]
    rw [hML, hEm, hT']
    rw [div_le_iff₀ (by positivity)]
    have hpos : 0 ≤ 2 * Real.pi * Real.exp 1 * x := by positivity
    calc 2 * Real.pi * (Real.exp 1 * x * (u ^ 2 + 1))
        = 2 * Real.pi * Real.exp 1 * x * (u ^ 2 + 1) := by ring
      _ ≤ 2 * Real.pi * Real.exp 1 * x * ((800 / c ^ 2 + 1) * Real.exp v) :=
          mul_le_mul_of_nonneg_left key hpos
      _ = 2 * Real.pi * Real.exp 1 * (800 / c ^ 2 + 1) * x * (Real.exp v)⁻¹ *
            (Real.exp v * Real.exp v) := by field_simp
  have hJfin : ‖∫ t : ℝ, g t‖ ≤ B' * x * Real.exp (-(c / 20) * u) := by
    have := le_trans hJ (add_le_add (add_le_add hP1 hP2) hP3)
    rw [hB']; linarith
  -- conclude
  have habs : |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * (x - n)| =
      x / (2 * Real.pi) * ‖∫ t : ℝ, g t‖ := by
    have := congrArg norm hPer
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (div_pos hx0 (by positivity))] at this
    exact this
  rw [habs]
  calc x / (2 * Real.pi) * ‖∫ t : ℝ, g t‖ ≤ x / (2 * Real.pi) * (B' * x * Real.exp (-(c / 20) * u)) :=
        mul_le_mul_of_nonneg_left hJfin (div_pos hx0 (by positivity)).le
    _ = B' / (2 * Real.pi) * x ^ 2 * Real.exp (-(c / 20) * u) := by ring
