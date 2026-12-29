/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.p244j_upper_induction`, Prove2Me theorem 6c6ce99f-281d-50cc-b246-f4df24b5b19d
  https://prove2.me/theorems/6c6ce99f-281d-50cc-b246-f4df24b5b19d
Submission 497b0679-7e56-407d-86e0-7c274f1f2d4a by vincentmele,
  submitted 2026-12-27 13:33 UTC, accepted 2026-12-27 13:37 UTC.
Statement by vincentmele, published 2026-12-27 13:28 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 13:37 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_p244j_upper_induction`;
  14 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import Theorems.Thm_GP2aLowerHalf_p244j_theta_upper
import Theorems.Thm_GP2aLowerHalf_p244j_smooth_recursion

namespace GP2aLowerHalf

open Real Finset

/-- Tangent-line bound for `v log v`. -/
private lemma p244jui_tangent (v w : ℝ) (hw : 0 ≤ w) (hwv : w ≤ v) (hv : 0 < v) :
    v * Real.log v - w * Real.log w ≤ (v - w) * (1 + Real.log v) := by
  rcases hw.lt_or_eq with hw0 | hw0
  · have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hw0 hv)
    rw [Real.log_div hw0.ne' hv.ne', inv_div] at h1
    have h2 : w * (1 - v / w) ≤ w * (Real.log w - Real.log v) := mul_le_mul_of_nonneg_left h1 hw
    have h3 : w * (1 - v / w) = w - v := by field_simp
    rw [h3] at h2
    nlinarith
  · subst hw0; simp; nlinarith

private lemma p244jui_psi_le (t y : ℝ) (ht : 0 ≤ t) : (PsiSmooth t y : ℝ) ≤ t := by
  unfold PsiSmooth
  have h1 : ((Finset.Icc 1 ⌊t⌋₊).filter fun n => ∀ p : ℕ, p ∈ n.primeFactors → (p : ℝ) ≤ y).card ≤
      ⌊t⌋₊ := (Finset.card_filter_le _ _).trans (by simp)
  exact (Nat.cast_le.2 h1).trans (Nat.floor_le ht)

private lemma p244jui_psi_zero (t y : ℝ) (ht : t < 1) : PsiSmooth t y = 0 := by
  unfold PsiSmooth
  have : ⌊t⌋₊ = 0 := Nat.floor_eq_zero.2 ht
  rw [this]; simp

private lemma p244jui_floor_lt (t d : ℝ) (ht : 2 ≤ t) (hd : 2 ≤ d) : ⌊t / d⌋₊ < ⌊t⌋₊ := by
  have h1 : (⌊t / d⌋₊ : ℝ) ≤ t / d := Nat.floor_le (by positivity)
  have h2 : t / d ≤ t / 2 := div_le_div_of_nonneg_left (by linarith) (by norm_num) hd
  have h3 : t < ⌊t⌋₊ + 1 := Nat.lt_floor_add_one t
  have : (⌊t / d⌋₊ : ℝ) < ⌊t⌋₊ := by linarith
  exact_mod_cast this

private lemma p244jui_geom (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, q ^ k ≤ q / (1 - q) := by
  have heq : ∀ K : ℕ, ∑ k ∈ Finset.Icc 1 K, q ^ k = q * (1 - q ^ K) / (1 - q) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      have : (1 - q) ≠ 0 := by linarith
      field_simp
      ring
  rw [heq K]
  apply div_le_div_of_nonneg_right _ (by linarith)
  have : 0 ≤ q ^ K := pow_nonneg hq0 K
  nlinarith

/-- Facts about `y ≥ exp(4/(1−ρ))`. -/
private lemma p244jui_consts (ρ y : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hy : Real.exp (4 / (1 - ρ)) ≤ y) :
    0 < Real.log y ∧ 2 ≤ y ∧ 4 ≤ (1 - ρ) * Real.log y ∧ Real.exp 1 * 4 * y ^ ρ ≤ y := by
  have h1ρ : 0 < 1 - ρ := by linarith
  have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos _) hy
  have hL4 : 4 / (1 - ρ) ≤ Real.log y := by
    rw [← Real.exp_le_exp, Real.exp_log hy0]; exact hy
  have hL4' : 4 ≤ (1 - ρ) * Real.log y := by rw [div_le_iff₀ h1ρ] at hL4; linarith
  have hLpos : 0 < Real.log y := lt_of_lt_of_le (by positivity) hL4
  refine ⟨hLpos, ?_, hL4', ?_⟩
  · have : Real.exp 1 ≤ y := le_trans (Real.exp_le_exp.2 (by
      rw [le_div_iff₀ h1ρ]; linarith)) hy
    linarith [Real.exp_one_gt_d9]
  · rw [Real.rpow_def_of_pos hy0]
    have h4 : Real.log 4 < 2 := by
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      rw [this]; linarith [Real.log_two_lt_d9]
    have : Real.exp 1 * 4 * Real.exp (Real.log y * ρ) = Real.exp (1 + Real.log 4 + Real.log y * ρ) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num)]
    rw [this]
    calc Real.exp (1 + Real.log 4 + Real.log y * ρ) ≤ Real.exp (Real.log y) := by
          apply Real.exp_le_exp.2; nlinarith
      _ = y := Real.exp_log hy0

/-- The inductive bound at `t/d`, `d ≥ 2`. -/
private lemma p244jui_term (ρ y t v A : ℝ) (N : ℕ) (hLpos : 0 < Real.log y)
    (ht2 : 2 ≤ t) (hflt : ⌊t⌋₊ ≤ N + 1) (hv : v = Real.log t / Real.log y)
    (hcap : v ≤ y ^ ρ) (hvpos : 0 < v) (hA : 0 ≤ A)
    (ih : ∀ t' : ℝ, ⌊t'⌋₊ ≤ N → 1 ≤ t' → Real.log t' / Real.log y ≤ y ^ ρ →
      (PsiSmooth t' y : ℝ) ≤ t' * A *
        Real.exp (-(Real.log t' / Real.log y * Real.log (Real.log t' / Real.log y))))
    (d : ℝ) (hd : 2 ≤ d) :
    (PsiSmooth (t / d) y : ℝ) ≤
      t * A * Real.exp (-(v * Real.log v)) / d * Real.exp ((1 + Real.log v) * (Real.log d / Real.log y)) := by
  have hd0 : 0 < d := by linarith
  have ht0 : 0 < t := by linarith
  rcases lt_or_ge (t / d) 1 with htd | htd
  · rw [p244jui_psi_zero _ _ htd]; simp only [Nat.cast_zero]; positivity
  · have hfl : ⌊t / d⌋₊ ≤ N := by
      have := p244jui_floor_lt t d ht2 hd; omega
    have hlogtd : Real.log (t / d) = Real.log t - Real.log d := Real.log_div ht0.ne' hd0.ne'
    have hld0 : 0 ≤ Real.log d := Real.log_nonneg (by linarith)
    have hcap' : Real.log (t / d) / Real.log y ≤ y ^ ρ := by
      refine le_trans ?_ (hv ▸ hcap)
      apply div_le_div_of_nonneg_right _ hLpos.le
      rw [hlogtd]; linarith
    have hih := ih (t / d) hfl htd hcap'
    have hw0 : 0 ≤ Real.log (t / d) / Real.log y := div_nonneg (Real.log_nonneg htd) hLpos.le
    have hwv : v - Real.log (t / d) / Real.log y = Real.log d / Real.log y := by
      rw [hv, hlogtd]; field_simp; ring
    have hwle : Real.log (t / d) / Real.log y ≤ v := by
      have : 0 ≤ Real.log d / Real.log y := div_nonneg hld0 hLpos.le
      linarith
    have htan := p244jui_tangent v _ hw0 hwle hvpos
    have hexp : Real.exp (-(Real.log (t / d) / Real.log y * Real.log (Real.log (t / d) / Real.log y))) ≤
        Real.exp (-(v * Real.log v)) * Real.exp ((1 + Real.log v) * (Real.log d / Real.log y)) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.2
      rw [← hwv]; nlinarith
    calc (PsiSmooth (t / d) y : ℝ)
        ≤ t / d * A * Real.exp (-(Real.log (t / d) / Real.log y *
            Real.log (Real.log (t / d) / Real.log y))) := hih
      _ ≤ t / d * A * (Real.exp (-(v * Real.log v)) *
            Real.exp ((1 + Real.log v) * (Real.log d / Real.log y))) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = _ := by ring

/-- The sum over the powers of one prime. -/
private lemma p244jui_pp (y t E lam σ₀ : ℝ) (K p : ℕ) (hpr : p.Prime) (hLpos : 0 < Real.log y)
    (hσ₀0 : 0 < σ₀) (hσ : σ₀ ≤ 1 - lam / Real.log y) (hE0 : 0 ≤ E)
    (hterm : ∀ d : ℝ, 2 ≤ d → (PsiSmooth (t / d) y : ℝ) ≤ E / d * Real.exp (lam * (Real.log d / Real.log y))) :
    ∑ k ∈ Finset.Icc 1 K, Real.log p * (PsiSmooth (t / p ^ k) y : ℝ) ≤
      E * (1 / (1 - Real.exp (-(σ₀ * Real.log 2)))) *
        (Real.log p / p * Real.exp (lam * Real.log p / Real.log y)) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hlp : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) hp2
  have hlp0 : 0 ≤ Real.log p := by linarith
  have hq₀1 : Real.exp (-(σ₀ * Real.log 2)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  set q : ℝ := Real.exp (-Real.log p + lam * Real.log p / Real.log y) with hq
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hqq₀ : q ≤ Real.exp (-(σ₀ * Real.log 2)) := by
    rw [hq]; apply Real.exp_le_exp.2
    have h1 : -Real.log p + lam * Real.log p / Real.log y = -(Real.log p * (1 - lam / Real.log y)) := by
      ring
    rw [h1, neg_le_neg_iff]
    nlinarith
  have hq1 : q < 1 := lt_of_le_of_lt hqq₀ hq₀1
  have hqp : q = (p : ℝ)⁻¹ * Real.exp (lam * Real.log p / Real.log y) := by
    rw [hq, Real.exp_add, Real.exp_neg, Real.exp_log hp0]
  have hk : ∀ k ∈ Finset.Icc 1 K, Real.log p * (PsiSmooth (t / p ^ k) y : ℝ) ≤
      Real.log p * (E * q ^ k) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
    have hpk : (2 : ℝ) ≤ (p : ℝ) ^ k := le_trans hp2 (le_self_pow₀ (by linarith) (by omega))
    have hpk0 : (0 : ℝ) < (p : ℝ) ^ k := by positivity
    have h := hterm ((p : ℝ) ^ k) hpk
    apply mul_le_mul_of_nonneg_left _ hlp0
    refine le_trans h (le_of_eq ?_)
    have hqk : q ^ k = ((p : ℝ) ^ k)⁻¹ * Real.exp (lam * (Real.log ((p : ℝ) ^ k) / Real.log y)) := by
      rw [hqp, mul_pow, inv_pow, ← Real.exp_nat_mul, Real.log_pow]
      congr 2; ring
    rw [hqk]; ring
  calc ∑ k ∈ Finset.Icc 1 K, Real.log p * (PsiSmooth (t / p ^ k) y : ℝ)
      ≤ ∑ k ∈ Finset.Icc 1 K, Real.log p * (E * q ^ k) := Finset.sum_le_sum hk
    _ = Real.log p * E * ∑ k ∈ Finset.Icc 1 K, q ^ k := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
    _ ≤ Real.log p * E * (q / (1 - q)) :=
        mul_le_mul_of_nonneg_left (p244jui_geom q hq0 hq1 K) (by positivity)
    _ ≤ Real.log p * E * (q * (1 / (1 - Real.exp (-(σ₀ * Real.log 2))))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [div_eq_mul_one_div]
        apply mul_le_mul_of_nonneg_left _ hq0
        apply one_div_le_one_div_of_le (by linarith); linarith
    _ = E * (1 / (1 - Real.exp (-(σ₀ * Real.log 2)))) *
          (Real.log p / p * Real.exp (lam * Real.log p / Real.log y)) := by
        rw [hqp]; field_simp

/-- Real-number bookkeeping of the main term. -/
private lemma p244jui_mainterm (E C v L lam : ℝ) (hE0 : 0 ≤ E) (hC : 0 ≤ C) (hv : 0 ≤ v) (hL : 0 ≤ L)
    (hexp : Real.exp lam = Real.exp 1 * v) (hlam : 32 * Real.exp 1 * C ≤ lam) (hlam1 : 1 ≤ lam) :
    E * C * (8 * Real.exp lam * L / lam) ≤ E * (v * L / 4) := by
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hE0
  rw [hexp, show C * (8 * (Real.exp 1 * v) * L / lam) = (8 * Real.exp 1 * C) * (v * L) / lam by ring,
    div_le_iff₀ (by linarith)]
  have : 0 ≤ v * L := mul_nonneg hv hL
  nlinarith

private lemma p244jui_yterm (E Ψ v L y : ℝ) (hE0 : 0 ≤ E) (hv : 0 ≤ v) (hL : 0 ≤ L) (hy0 : 0 < y)
    (h : Ψ ≤ E / y * (Real.exp 1 * v)) (hvy : Real.exp 1 * 4 * v ≤ y) :
    Ψ * (v * L) ≤ E * (v * L / 4) := by
  have hvL : 0 ≤ v * L := mul_nonneg hv hL
  calc Ψ * (v * L) ≤ E / y * (Real.exp 1 * v) * (v * L) := mul_le_mul_of_nonneg_right h hvL
    _ ≤ E * (v * L / 4) := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hy0]
        have : 0 ≤ E * v * L := by positivity
        nlinarith

private lemma p244jui_combine (Ψ E v L S₁ S₂ : ℝ) (hΨ0 : 0 ≤ Ψ) (hv2 : 2 ≤ v) (hL : 0 < L)
    (hrec : Ψ * ((v - 1) * L) ≤ S₁ + S₂) (h1 : S₁ ≤ E * (v * L / 4)) (h2 : S₂ ≤ E * (v * L / 4)) :
    Ψ ≤ E := by
  have hvL : 0 < v * L / 2 := by positivity
  have h3 : Ψ * (v * L / 2) ≤ Ψ * ((v - 1) * L) := by
    apply mul_le_mul_of_nonneg_left _ hΨ0; nlinarith
  have h4 : Ψ * (v * L / 2) ≤ E * (v * L / 2) := by linarith
  exact le_of_mul_le_mul_right h4 hvL

/-- The induction step for `v > u₀`. -/
private lemma p244jui_step (ρ y t u₀ A : ℝ) (N : ℕ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hy : Real.exp (4 / (1 - ρ)) ≤ y)
    (hlogu₀ : Real.log u₀ = 32 * Real.exp 1 * (1 / (1 - Real.exp (-((1 - ρ) / 2 * Real.log 2)))))
    (hu₀2 : 2 ≤ u₀) (hA : 0 ≤ A) (hflt : ⌊t⌋₊ ≤ N + 1) (ht1 : 1 ≤ t)
    (hcap : Real.log t / Real.log y ≤ y ^ ρ) (hvu : u₀ < Real.log t / Real.log y)
    (ih : ∀ t' : ℝ, ⌊t'⌋₊ ≤ N → 1 ≤ t' → Real.log t' / Real.log y ≤ y ^ ρ →
      (PsiSmooth t' y : ℝ) ≤ t' * A *
        Real.exp (-(Real.log t' / Real.log y * Real.log (Real.log t' / Real.log y)))) :
    (PsiSmooth t y : ℝ) ≤ t * A *
      Real.exp (-(Real.log t / Real.log y * Real.log (Real.log t / Real.log y))) := by
  obtain ⟨hLpos, hy2, hL4', hyρ⟩ := p244jui_consts ρ y hρ0 hρ1 hy
  have hy0 : 0 < y := by linarith
  set v : ℝ := Real.log t / Real.log y with hv
  have hv2 : 2 ≤ v := by linarith
  have hvpos : 0 < v := by linarith
  have hlogt : Real.log t = v * Real.log y := by rw [hv]; field_simp
  have ht0 : 0 < t := by linarith
  have hty : y ≤ t := by
    have : Real.log y ≤ Real.log t := by nlinarith
    exact (Real.log_le_log_iff hy0 ht0).1 this
  have ht2 : 2 ≤ t := le_trans hy2 hty
  have hlogv : Real.log v ≤ ρ * Real.log y := by
    have := Real.log_le_log hvpos hcap
    rwa [Real.log_rpow hy0] at this
  have hlogv0 : 0 ≤ Real.log v := Real.log_nonneg (by linarith)
  have hlam1 : 1 ≤ 1 + Real.log v := by linarith
  have hlamL : 1 + Real.log v ≤ Real.log y := by nlinarith
  have hσ : (1 - ρ) / 2 ≤ 1 - (1 + Real.log v) / Real.log y := by
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hLpos]; nlinarith
  have hexplam : Real.exp (1 + Real.log v) = Real.exp 1 * v := by
    rw [Real.exp_add, Real.exp_log hvpos]
  set E : ℝ := t * A * Real.exp (-(v * Real.log v)) with hE
  have hE0 : 0 ≤ E := by positivity
  have hterm : ∀ d : ℝ, 2 ≤ d → (PsiSmooth (t / d) y : ℝ) ≤
      E / d * Real.exp ((1 + Real.log v) * (Real.log d / Real.log y)) := by
    intro d hd
    exact p244jui_term ρ y t v A N hLpos ht2 hflt hv hcap hvpos hA ih d hd
  obtain ⟨K, hK⟩ : ∃ K : ℕ, t < 2 ^ (K + 1) := by
    obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt t (by norm_num : (1 : ℝ) < 2)
    exact ⟨K, lt_of_lt_of_le hK (pow_le_pow_right₀ (by norm_num) (Nat.le_succ K))⟩
  have hrec := p244j_smooth_recursion y t K hy2 hty hK
  have hσ₀0 : 0 < (1 - ρ) / 2 := by linarith
  have hC0 : 0 ≤ 1 / (1 - Real.exp (-((1 - ρ) / 2 * Real.log 2))) := by
    have : Real.exp (-((1 - ρ) / 2 * Real.log 2)) < 1 :=
      Real.exp_lt_one_iff.2 (by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); nlinarith)
    apply div_nonneg zero_le_one; linarith
  have hsumP : ∑ p ∈ (Finset.Ioc 0 ⌊y⌋₊).filter Nat.Prime, ∑ k ∈ Finset.Icc 1 K,
      Real.log p * (PsiSmooth (t / p ^ k) y : ℝ) ≤
        E * (1 / (1 - Real.exp (-((1 - ρ) / 2 * Real.log 2)))) *
          (8 * Real.exp (1 + Real.log v) * Real.log y / (1 + Real.log v)) := by
    calc _ ≤ ∑ p ∈ (Finset.Ioc 0 ⌊y⌋₊).filter Nat.Prime,
            E * (1 / (1 - Real.exp (-((1 - ρ) / 2 * Real.log 2)))) *
              (Real.log p / p * Real.exp ((1 + Real.log v) * Real.log p / Real.log y)) := by
          apply Finset.sum_le_sum
          intro p hp
          exact p244jui_pp y t E (1 + Real.log v) ((1 - ρ) / 2) K p (Finset.mem_filter.1 hp).2
            hLpos hσ₀0 hσ hE0 hterm
      _ = E * (1 / (1 - Real.exp (-((1 - ρ) / 2 * Real.log 2)))) *
            ∑ p ∈ (Finset.Ioc 0 ⌊y⌋₊).filter Nat.Prime,
              Real.log p / p * Real.exp ((1 + Real.log v) * Real.log p / Real.log y) := by
          rw [Finset.mul_sum]
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact p244j_theta_upper y (1 + Real.log v) hy2 hlam1 hlamL
  have hlamb : 32 * Real.exp 1 * (1 / (1 - Real.exp (-((1 - ρ) / 2 * Real.log 2)))) ≤
      1 + Real.log v := by
    rw [← hlogu₀]; linarith [Real.log_le_log (by linarith) hvu.le]
  have hmain := p244jui_mainterm E _ v (Real.log y) (1 + Real.log v) hE0 hC0 hvpos.le hLpos.le
    hexplam hlamb hlam1
  have hyterm : (PsiSmooth (t / y) y : ℝ) * Real.log t ≤ E * (v * Real.log y / 4) := by
    have h := hterm y hy2
    rw [div_self hLpos.ne', mul_one, hexplam] at h
    rw [hlogt]
    have hvy : Real.exp 1 * 4 * v ≤ y := le_trans (by nlinarith [Real.exp_pos 1]) hyρ
    exact p244jui_yterm E _ v (Real.log y) y hE0 hvpos.le hLpos.le hy0 h hvy
  have hlogty : Real.log (t / y) = (v - 1) * Real.log y := by
    rw [Real.log_div ht0.ne' hy0.ne', hlogt]; ring
  rw [hlogty] at hrec
  exact p244jui_combine _ E v (Real.log y) _ _ (Nat.cast_nonneg _) hv2 hLpos hrec
    (hsumP.trans hmain) hyterm

/-- The induction on `⌊t⌋₊`. -/
private lemma p244jui_core (ρ u₀ y : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hlogu₀ : Real.log u₀ = 32 * Real.exp 1 * (1 / (1 - Real.exp (-((1 - ρ) / 2 * Real.log 2)))))
    (hu₀2 : 2 ≤ u₀) (hy : Real.exp (4 / (1 - ρ)) ≤ y) :
    ∀ N : ℕ, ∀ t : ℝ, ⌊t⌋₊ ≤ N → 1 ≤ t → Real.log t / Real.log y ≤ y ^ ρ →
      (PsiSmooth t y : ℝ) ≤ t * Real.exp (u₀ * Real.log u₀) *
        Real.exp (-(Real.log t / Real.log y * Real.log (Real.log t / Real.log y))) := by
  obtain ⟨hLpos, _, _, _⟩ := p244jui_consts ρ y hρ0 hρ1 hy
  have hA0 : 0 ≤ Real.exp (u₀ * Real.log u₀) := (Real.exp_pos _).le
  have hlogu₀0 : 0 ≤ Real.log u₀ := Real.log_nonneg (by linarith)
  intro N
  induction N with
  | zero =>
    intro t ht h1 _
    have : 1 ≤ ⌊t⌋₊ := Nat.one_le_floor_iff _ |>.2 h1
    omega
  | succ N ih =>
    intro t ht h1 hcap
    by_cases hvu : Real.log t / Real.log y ≤ u₀
    · have hv0 : 0 ≤ Real.log t / Real.log y := div_nonneg (Real.log_nonneg h1) hLpos.le
      have hg : Real.log t / Real.log y * Real.log (Real.log t / Real.log y) ≤ u₀ * Real.log u₀ := by
        rcases le_or_gt (Real.log t / Real.log y) 1 with hv1 | hv1
        · have : Real.log t / Real.log y * Real.log (Real.log t / Real.log y) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hv0 (Real.log_nonpos hv0 hv1)
          nlinarith
        · have hlv : Real.log (Real.log t / Real.log y) ≤ Real.log u₀ :=
            Real.log_le_log (by linarith) hvu
          have hlv0 : 0 ≤ Real.log (Real.log t / Real.log y) := Real.log_nonneg hv1.le
          nlinarith
      have hE : 1 ≤ Real.exp (u₀ * Real.log u₀) *
          Real.exp (-(Real.log t / Real.log y * Real.log (Real.log t / Real.log y))) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
      calc (PsiSmooth t y : ℝ) ≤ t := p244jui_psi_le t y (by linarith)
        _ ≤ t * (Real.exp (u₀ * Real.log u₀) *
            Real.exp (-(Real.log t / Real.log y * Real.log (Real.log t / Real.log y)))) :=
          le_mul_of_one_le_right (by linarith) hE
        _ = _ := by ring
    · push Not at hvu
      exact p244jui_step ρ y t u₀ _ N hρ0 hρ1 hy hlogu₀ hu₀2 hA0 ht h1 hcap hvu ih

private lemma p244jui_main (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ u₀ y₀ : ℝ, 1 ≤ u₀ ∧ ∀ y t : ℝ, y₀ ≤ y → 1 ≤ t → Real.log t / Real.log y ≤ y ^ ρ →
      (PsiSmooth t y : ℝ) ≤ t * Real.exp (u₀ * Real.log u₀) *
        Real.exp (-(Real.log t / Real.log y * Real.log (Real.log t / Real.log y))) := by
  set C : ℝ := 1 / (1 - Real.exp (-((1 - ρ) / 2 * Real.log 2))) with hC
  have hq : Real.exp (-((1 - ρ) / 2 * Real.log 2)) < 1 :=
    Real.exp_lt_one_iff.2 (by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); nlinarith)
  have hq0 : 0 < Real.exp (-((1 - ρ) / 2 * Real.log 2)) := Real.exp_pos _
  have hC1 : 1 ≤ C := by rw [hC, le_div_iff₀ (by linarith)]; linarith
  have hu₀2 : 2 ≤ Real.exp (32 * Real.exp 1 * C) := by
    have : (1 : ℝ) ≤ 32 * Real.exp 1 * C := by nlinarith [Real.exp_one_gt_d9]
    calc (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      _ ≤ _ := Real.exp_le_exp.2 this
  refine ⟨Real.exp (32 * Real.exp 1 * C), Real.exp (4 / (1 - ρ)), by linarith, ?_⟩
  intro y t hy ht hcap
  exact p244jui_core ρ _ y hρ0 hρ1 (Real.log_exp _) hu₀2 hy ⌊t⌋₊ t le_rfl ht hcap

end GP2aLowerHalf

open GP2aLowerHalf

theorem _root_.P2MRelease.sol_GP2aLowerHalf_p244j_upper_induction (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ u₀ y₀ : ℝ, 1 ≤ u₀ ∧ ∀ y t : ℝ, y₀ ≤ y → 1 ≤ t → Real.log t / Real.log y ≤ y ^ ρ →
      (PsiSmooth t y : ℝ) ≤ t * Real.exp (u₀ * Real.log u₀) *
        Real.exp (-(Real.log t / Real.log y * Real.log (Real.log t / Real.log y))) :=
  p244jui_main ρ hρ0 hρ1
