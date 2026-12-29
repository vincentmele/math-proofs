/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `CarmichaelShort.l22_logDeriv_LFunction_bound`, Prove2Me theorem dcaa333f-35d3-5a4e-ab9b-8fa330b0c45d
  https://prove2.me/theorems/dcaa333f-35d3-5a4e-ab9b-8fa330b0c45d
Submission 17cfc8b0-49d1-4660-b4bc-58453ea77810 by vincentmele,
  submitted 2026-12-23 06:20 UTC, accepted 2026-12-23 06:21 UTC.
Statement by vincentmele, published 2026-12-23 05:19 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 06:21 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_CarmichaelShort_l22_logDeriv_LFunction_bound`;
  5 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
import Theorems.Thm_ZeroFreeBridge_norm_logDeriv_le_of_log_norm_le_interior
import Theorems.Thm_Davenport_norm_LFunction_le_of_re_pos
import Theorems.Thm_DirichletLFunctions_LFunction_center_lower
set_option autoImplicit false

open Real Filter
open scoped Topology
open CarmichaelShort



-- Hypotheses: statements of three platform theorems (Proved, public), stated as Props.
/-- `ZeroFreeBridge.norm_logDeriv_le_of_log_norm_le_interior` (e46b601f). -/
private def BridgeStatement : Prop :=
  ∀ {g : ℂ → ℂ} {c z₀ : ℂ} {R M' : ℝ},
    0 < M' → ‖z₀ - c‖ < R →
    DifferentiableOn ℂ g (Metric.ball c R) → (∀ z ∈ Metric.ball c R, g z ≠ 0) →
    (∀ z ∈ Metric.ball c R, Real.log ‖g z‖ - Real.log ‖g c‖ ≤ M') →
    ‖logDeriv g z₀‖ ≤ 4 * M' * (R + ‖z₀ - c‖) / (R - ‖z₀ - c‖) ^ 2

/-- `Davenport.norm_LFunction_le_of_re_pos` (c5c90f21). -/
private def DavenportStatement : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ (s : ℂ), 0 < s.re →
    ‖DirichletCharacter.LFunction χ s‖ ≤ ‖s‖ * q / s.re

/-- `DirichletLFunctions.LFunction_center_lower` (84dc59b8). -/
private def CenterLowerStatement : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ},
    2 ≤ s.re → (1 : ℝ) / 4 ≤ ‖DirichletCharacter.LFunction χ s‖

/-- Step 1 of the proof of Lemma 2.2: under GRH, L'/L at every height, χ non-principal. -/
private theorem logDeriv_LFunction_bound (hBC : BridgeStatement) (hDav : DavenportStatement)
    (hLow : CenterLowerStatement) (hGRH : ABCarmichael.GRHStatement)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (σ t : ℝ)
    (hσ : 1 / 2 < σ) (hσ2 : σ ≤ 2) :
    ‖logDeriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      12 * Real.log (8 * q * (4 + |t|)) / (σ - 1 / 2) ^ 2 := by
  have hq : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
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
  set c : ℂ := 2 + (t : ℂ) * Complex.I with hc
  set M' : ℝ := Real.log (8 * q * (4 + |t|)) with hM'
  have hMpos : 0 < M' := by
    apply Real.log_pos
    nlinarith
  have hball : ∀ z ∈ Metric.ball c (3 / 2 : ℝ), 1 / 2 < z.re ∧ ‖z‖ ≤ 7 / 2 + |t| := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have h1 : |(z - c).re| ≤ ‖z - c‖ := Complex.abs_re_le_norm _
    have h2 : (z - c).re = z.re - 2 := by simp [hcre]
    rw [h2] at h1
    have h3 := (abs_le.mp h1).1
    refine ⟨by linarith, ?_⟩
    calc ‖z‖ = ‖(z - c) + c‖ := by congr 1; ring
      _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
      _ ≤ 7 / 2 + |t| := by linarith
  have hne : ∀ z ∈ Metric.ball c (3 / 2 : ℝ), DirichletCharacter.LFunction χ z ≠ 0 := by
    intro z hz
    refine hGRH q χ z (hball z hz).1 ?_
    rintro ⟨h, _⟩
    exact hχ h
  have hcL : (1 : ℝ) / 4 ≤ ‖DirichletCharacter.LFunction χ c‖ := hLow χ (by rw [hcre])
  have hcpos : 0 < ‖DirichletCharacter.LFunction χ c‖ := by linarith
  have hbd : ∀ z ∈ Metric.ball c (3 / 2 : ℝ),
      Real.log ‖DirichletCharacter.LFunction χ z‖ - Real.log ‖DirichletCharacter.LFunction χ c‖ ≤ M' := by
    intro z hz
    obtain ⟨hre, hzn⟩ := hball z hz
    have hpos : 0 < ‖DirichletCharacter.LFunction χ z‖ := norm_pos_iff.mpr (hne z hz)
    have hD := hDav q χ hχ z (by linarith)
    have hle : ‖DirichletCharacter.LFunction χ z‖ ≤ 2 * q * (4 + |t|) := by
      refine hD.trans ?_
      rw [div_le_iff₀ (by linarith)]
      have hA : 0 ≤ (q : ℝ) * (4 + |t|) := by positivity
      have h1 : ‖z‖ * q ≤ (4 + |t|) * q := by nlinarith
      nlinarith [mul_nonneg hA (sub_nonneg.2 hre.le)]
    have hl1 : Real.log ‖DirichletCharacter.LFunction χ z‖ ≤ Real.log (2 * q * (4 + |t|)) :=
      Real.log_le_log hpos hle
    have hl2 : Real.log (1 / 4 : ℝ) ≤ Real.log ‖DirichletCharacter.LFunction χ c‖ :=
      Real.log_le_log (by norm_num) hcL
    have hl3 : Real.log (8 * q * (4 + |t|)) = Real.log (2 * q * (4 + |t|)) + Real.log 4 := by
      rw [← Real.log_mul (by positivity) (by norm_num)]
      congr 1; ring
    have hl4 : Real.log (1 / 4 : ℝ) = - Real.log 4 := by
      rw [one_div, Real.log_inv]
    rw [hM', hl3]
    linarith
  have hdiffOn : DifferentiableOn ℂ (DirichletCharacter.LFunction χ) (Metric.ball c (3 / 2 : ℝ)) :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn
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

private theorem solution_local : ∀ (hBC : BridgeStatement) (hDav : DavenportStatement)
    (hLow : CenterLowerStatement) (hGRH : ABCarmichael.GRHStatement)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (σ t : ℝ)
    (hσ : 1 / 2 < σ) (hσ2 : σ ≤ 2),
    ‖logDeriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      12 * Real.log (8 * q * (4 + |t|)) / (σ - 1 / 2) ^ 2 :=
  @logDeriv_LFunction_bound


theorem _root_.P2MRelease.sol_CarmichaelShort_l22_logDeriv_LFunction_bound (hGRH : ABCarmichael.GRHStatement)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (σ t : ℝ)
    (hσ : 1 / 2 < σ) (hσ2 : σ ≤ 2) :
    ‖logDeriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      12 * Real.log (8 * q * (4 + |t|)) / (σ - 1 / 2) ^ 2 := by
  exact logDeriv_LFunction_bound (by intro g c z₀ R M' h1 h2 h3 h4 h5; exact ZeroFreeBridge.norm_logDeriv_le_of_log_norm_le_interior h1 h2 h3 h4 h5) (by intro q _ χ hχ s hs; exact Davenport.norm_LFunction_le_of_re_pos q χ hχ s hs) (by intro q _ χ s hs; exact DirichletLFunctions.LFunction_center_lower χ hs) hGRH q χ hχ σ t hσ hσ2
