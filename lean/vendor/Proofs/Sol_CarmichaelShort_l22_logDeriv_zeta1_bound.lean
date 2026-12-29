/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `CarmichaelShort.l22_logDeriv_zeta1_bound`, Prove2Me theorem d40eedac-f610-50f5-a5bc-abbe1be9af46
  https://prove2.me/theorems/d40eedac-f610-50f5-a5bc-abbe1be9af46
Submission 0653f843-4e4d-4f84-afbf-046addf1398f by vincentmele,
  submitted 2026-12-23 06:21 UTC, accepted 2026-12-23 06:22 UTC.
Statement by vincentmele, published 2026-12-23 05:19 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 06:22 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_CarmichaelShort_l22_logDeriv_zeta1_bound`;
  5 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
import Theorems.Thm_ZeroFreeBridge_norm_logDeriv_le_of_log_norm_le_interior
import Theorems.Thm_GlobalTheory_T_norm_riemannZeta_sub_partial_sum_le
set_option autoImplicit false

open Real Filter
open scoped Topology
open CarmichaelShort



/-- `ZeroFreeBridge.norm_logDeriv_le_of_log_norm_le_interior` (e46b601f, Proved, public). -/
private def BridgeStatement : Prop :=
  ∀ {g : ℂ → ℂ} {c z₀ : ℂ} {R M' : ℝ},
    0 < M' → ‖z₀ - c‖ < R →
    DifferentiableOn ℂ g (Metric.ball c R) → (∀ z ∈ Metric.ball c R, g z ≠ 0) →
    (∀ z ∈ Metric.ball c R, Real.log ‖g z‖ - Real.log ‖g c‖ ≤ M') →
    ‖logDeriv g z₀‖ ≤ 4 * M' * (R + ‖z₀ - c‖) / (R - ‖z₀ - c‖) ^ 2

/-- `GlobalTheory.T.norm_riemannZeta_sub_partial_sum_le` (3a8741e3, Proved, public). -/
private def ZetaPartialStatement : Prop :=
  ∀ s : ℂ, 0 < s.re → s ≠ 1 → ∀ M : ℕ, 1 ≤ M →
    ‖riemannZeta s - ∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-s) - (M : ℂ) ^ (1 - s) / (s - 1)‖ ≤
      ‖s‖ / s.re * (M : ℝ) ^ (-s.re)

/-- lower bound for zeta on the line Re s = 2 -/
private theorem zeta_lower_re_two (t : ℝ) :
    (1 : ℝ) / 3 ≤ ‖riemannZeta ((2 : ℂ) + (t : ℂ) * Complex.I)‖ := by
  set s : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I with hs
  have hre : s.re = 2 := by simp [hs]
  have hs1 : 1 < s.re := by rw [hre]; norm_num
  have hz := zeta_eq_tsum_one_div_nat_add_one_cpow hs1
  have hsum : Summable (fun n : ℕ => (1 : ℂ) / ((n : ℂ) + 1) ^ s) := by
    have := (Complex.summable_one_div_nat_cpow (p := s)).mpr hs1
    exact (summable_nat_add_iff 1).mpr this |>.congr (fun n => by push_cast; rfl)
  have hz2 : riemannZeta s = 1 + ∑' n : ℕ, (1 : ℂ) / ((n : ℂ) + 1 + 1) ^ s := by
    rw [hz, hsum.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_add, Complex.one_cpow, div_one]
    congr 1
    apply tsum_congr
    intro n; push_cast; rfl
  have h1 : HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) (π ^ 2 / 6) := hasSum_zeta_two
  have h2 : HasSum (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) (π ^ 2 / 6) := by
    have := (hasSum_nat_add_iff' 1).mpr h1
    simpa using this
  have h3 : HasSum (fun n : ℕ => (1 : ℝ) / ((n + 1 + 1 : ℕ) : ℝ) ^ 2) (π ^ 2 / 6 - 1) := by
    have := (hasSum_nat_add_iff' 1).mpr h2
    simpa using this
  have hb : ‖∑' n : ℕ, (1 : ℂ) / ((n : ℂ) + 1 + 1) ^ s‖ ≤ π ^ 2 / 6 - 1 := by
    refine tsum_of_norm_bounded h3 (fun n => ?_)
    have hb : ((n : ℂ) + 1 + 1) = (((n : ℝ) + 1 + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [norm_div, norm_one, hb, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), hre]
    have : (((n : ℝ) + 1 + 1) ^ (2 : ℝ)) = (((n : ℝ) + 1 + 1) ^ 2) := by
      exact_mod_cast Real.rpow_natCast ((n : ℝ) + 1 + 1) 2
    rw [this]
    push_cast
    exact le_rfl
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have : π ^ 2 / 6 - 1 < 2 / 3 := by nlinarith
  rw [hz2]
  have := norm_sub_norm_le (1 : ℂ) (-(∑' n : ℕ, (1 : ℂ) / ((n : ℂ) + 1 + 1) ^ s))
  rw [sub_neg_eq_add, norm_neg, norm_one] at this
  linarith

private theorem logDeriv_zeta1_bound (hBC : BridgeStatement) (hZ : ZetaPartialStatement)
    (hGRH : ABCarmichael.GRHStatement) (σ t : ℝ) (hσ : 1 / 2 < σ) (hσ2 : σ ≤ 2) :
    ‖logDeriv riemannZeta₁ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      12 * Real.log (9 * (4 + |t|) ^ 2) / (σ - 1 / 2) ^ 2 := by
  have ht : (0 : ℝ) ≤ |t| := abs_nonneg t
  have hdiff : ((σ : ℂ) + (t : ℂ) * Complex.I) - (2 + (t : ℂ) * Complex.I) = ((σ - 2 : ℝ) : ℂ) := by
    push_cast; ring
  have hd : ‖((σ : ℂ) + (t : ℂ) * Complex.I) - (2 + (t : ℂ) * Complex.I)‖ = 2 - σ := by
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    ring
  have hcnorm : ‖(2 + (t : ℂ) * Complex.I)‖ ≤ 2 + |t| := by
    calc ‖(2 + (t : ℂ) * Complex.I)‖ ≤ ‖(2 : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = 2 + |t| := by simp
  have hcre : (2 + (t : ℂ) * Complex.I).re = 2 := by simp
  have h1t : ‖(1 : ℂ) + (t : ℂ) * Complex.I‖ ≤ 1 + |t| := by
    calc ‖(1 : ℂ) + (t : ℂ) * Complex.I‖ ≤ ‖(1 : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = 1 + |t| := by simp
  have h1t' : 1 ≤ ‖(1 : ℂ) + (t : ℂ) * Complex.I‖ := by
    have := Complex.abs_re_le_norm ((1 : ℂ) + (t : ℂ) * Complex.I)
    simpa using this
  set c : ℂ := 2 + (t : ℂ) * Complex.I with hc
  set M' : ℝ := Real.log (9 * (4 + |t|) ^ 2) with hM'
  have hMpos : 0 < M' := by
    apply Real.log_pos
    nlinarith
  have hball : ∀ z ∈ Metric.ball c (3 / 2 : ℝ),
      1 / 2 < z.re ∧ ‖z‖ ≤ 7 / 2 + |t| ∧ ‖z - 1‖ ≤ 5 / 2 + |t| := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have h1 : |(z - c).re| ≤ ‖z - c‖ := Complex.abs_re_le_norm _
    have h2 : (z - c).re = z.re - 2 := by simp [hcre]
    rw [h2] at h1
    have h3 := (abs_le.mp h1).1
    refine ⟨by linarith, ?_, ?_⟩
    · calc ‖z‖ = ‖(z - c) + c‖ := by congr 1; ring
        _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
        _ ≤ 7 / 2 + |t| := by linarith
    · calc ‖z - 1‖ = ‖(z - c) + ((1 : ℂ) + (t : ℂ) * Complex.I)‖ := by
            congr 1; rw [hc]; ring
        _ ≤ ‖z - c‖ + ‖(1 : ℂ) + (t : ℂ) * Complex.I‖ := norm_add_le _ _
        _ ≤ 5 / 2 + |t| := by linarith
  have hgz : ∀ z : ℂ, z ≠ 1 → riemannZeta₁ z = (z - 1) * riemannZeta z := by
    intro z hz
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz
    rw [riemannZeta_eq_inv_sub_mul hz]
    field_simp
  have hne : ∀ z ∈ Metric.ball c (3 / 2 : ℝ), riemannZeta₁ z ≠ 0 := by
    intro z hz
    by_cases hz1 : z = 1
    · rw [hz1, riemannZeta₁_one]; exact one_ne_zero
    · rw [hgz z hz1]
      have hζ : riemannZeta z ≠ 0 := by
        have := hGRH 1 (1 : DirichletCharacter ℂ 1) z (hball z hz).1 (fun h => hz1 h.2)
        rwa [DirichletCharacter.LFunction_modOne_eq] at this
      exact mul_ne_zero (sub_ne_zero.mpr hz1) hζ
  have hcL : (1 : ℝ) / 3 ≤ ‖riemannZeta₁ c‖ := by
    have hc1 : c ≠ 1 := by
      intro h
      have := congrArg Complex.re h
      rw [hcre] at this; norm_num at this
    rw [hgz c hc1]
    have hzl := zeta_lower_re_two t
    rw [norm_mul]
    have : c - 1 = (1 : ℂ) + (t : ℂ) * Complex.I := by rw [hc]; ring
    rw [this]
    have hn0 : 0 ≤ ‖riemannZeta c‖ := norm_nonneg _
    nlinarith
  have hbd : ∀ z ∈ Metric.ball c (3 / 2 : ℝ),
      Real.log ‖riemannZeta₁ z‖ - Real.log ‖riemannZeta₁ c‖ ≤ M' := by
    intro z hz
    obtain ⟨hre, hzn, hz1n⟩ := hball z hz
    have hpos : 0 < ‖riemannZeta₁ z‖ := norm_pos_iff.mpr (hne z hz)
    have hle : ‖riemannZeta₁ z‖ ≤ 3 * (4 + |t|) ^ 2 := by
      by_cases hz1 : z = 1
      · rw [hz1, riemannZeta₁_one]
        simp
        nlinarith
      · have hZz := hZ z (by linarith) hz1 1 le_rfl
        simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Complex.one_cpow,
          Real.one_rpow, mul_one, one_div] at hZz
        have hzm : ‖z‖ / z.re ≤ 7 + 2 * |t| := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith
        have hnz : 0 ≤ ‖z - 1‖ := norm_nonneg _
        have heq : riemannZeta₁ z = (z - 1) * (riemannZeta z - 1 - (z - 1)⁻¹) + (z - 1) + 1 := by
          have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
          rw [hgz z hz1]
          field_simp
          ring
        have hZz' : ‖riemannZeta z - 1 - (z - 1)⁻¹‖ ≤ 7 + 2 * |t| := by
          simpa using hZz.trans hzm
        have h4 : ‖riemannZeta₁ z‖ ≤ ‖z - 1‖ * (7 + 2 * |t|) + ‖z - 1‖ + 1 := by
          rw [heq]
          calc ‖(z - 1) * (riemannZeta z - 1 - (z - 1)⁻¹) + (z - 1) + 1‖
              ≤ ‖(z - 1) * (riemannZeta z - 1 - (z - 1)⁻¹) + (z - 1)‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
            _ ≤ ‖(z - 1) * (riemannZeta z - 1 - (z - 1)⁻¹)‖ + ‖z - 1‖ + ‖(1 : ℂ)‖ := by
                gcongr; exact norm_add_le _ _
            _ ≤ ‖z - 1‖ * (7 + 2 * |t|) + ‖z - 1‖ + 1 := by
                rw [norm_mul, norm_one]
                gcongr
        nlinarith [mul_le_mul_of_nonneg_right hz1n (by linarith : (0 : ℝ) ≤ 7 + 2 * |t|)]
    have hl1 : Real.log ‖riemannZeta₁ z‖ ≤ Real.log (3 * (4 + |t|) ^ 2) :=
      Real.log_le_log hpos hle
    have hl2 : Real.log (1 / 3 : ℝ) ≤ Real.log ‖riemannZeta₁ c‖ :=
      Real.log_le_log (by norm_num) hcL
    have hl3 : Real.log (9 * (4 + |t|) ^ 2) = Real.log (3 * (4 + |t|) ^ 2) + Real.log 3 := by
      rw [← Real.log_mul (by positivity) (by norm_num)]
      congr 1; ring
    have hl4 : Real.log (1 / 3 : ℝ) = - Real.log 3 := by
      rw [one_div, Real.log_inv]
    rw [hM', hl3]
    linarith
  have hdiffOn : DifferentiableOn ℂ riemannZeta₁ (Metric.ball c (3 / 2 : ℝ)) :=
    differentiable_riemannZeta₁.differentiableOn
  have hlt : ‖((σ : ℂ) + (t : ℂ) * Complex.I) - c‖ < 3 / 2 := by
    rw [hc, hd]; linarith
  have key := hBC hMpos hlt hdiffOn hne hbd
  rw [hc, hd] at key
  have hp : (0 : ℝ) < σ - 1 / 2 := by linarith
  have e1 : (3 / 2 : ℝ) - (2 - σ) = σ - 1 / 2 := by ring
  rw [e1] at key
  refine key.trans ?_
  calc 4 * M' * (3 / 2 + (2 - σ)) / (σ - 1 / 2) ^ 2 ≤ 4 * M' * 3 / (σ - 1 / 2) ^ 2 := by
        gcongr; linarith
    _ = 12 * M' / (σ - 1 / 2) ^ 2 := by ring

private theorem solution_local : ∀ (hBC : BridgeStatement) (hZ : ZetaPartialStatement)
    (hGRH : ABCarmichael.GRHStatement) (σ t : ℝ) (hσ : 1 / 2 < σ) (hσ2 : σ ≤ 2),
    ‖logDeriv riemannZeta₁ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      12 * Real.log (9 * (4 + |t|) ^ 2) / (σ - 1 / 2) ^ 2 :=
  @logDeriv_zeta1_bound


theorem _root_.P2MRelease.sol_CarmichaelShort_l22_logDeriv_zeta1_bound (hGRH : ABCarmichael.GRHStatement) (σ t : ℝ) (hσ : 1 / 2 < σ) (hσ2 : σ ≤ 2) :
    ‖logDeriv riemannZeta₁ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      12 * Real.log (9 * (4 + |t|) ^ 2) / (σ - 1 / 2) ^ 2 := by
  exact logDeriv_zeta1_bound (by intro g c z₀ R M' h1 h2 h3 h4 h5; exact ZeroFreeBridge.norm_logDeriv_le_of_log_norm_le_interior h1 h2 h3 h4 h5) (by intro s h1 h2 M hM; exact GlobalTheory.T.norm_riemannZeta_sub_partial_sum_le s h1 h2 M hM) hGRH σ t hσ hσ2
