/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246i_gint`, Prove2Me theorem 07e77c91-5dc5-57b6-9779-cd768f4a875a
  https://prove2.me/theorems/07e77c91-5dc5-57b6-9779-cd768f4a875a
Submission a0bef891-c533-4814-8b22-a6abc05400ba by vincentmele,
  submitted 2026-12-30 07:44 UTC, accepted 2026-12-30 07:47 UTC.
Statement by vincentmele, published 2026-12-30 07:35 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 07:47 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246i_gint`;
  15 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Theorems.Thm_Complex_gamma_ratio_fixed_shift_vertical_bound

/-!
# The gamma-factor kernel is integrable on `Re s = -1/4`

For `s = -1/4 + it`, `Γ_ℝ(1-s)/Γ_ℝ(s) = π^{-3/4} Γ((1-s)/2)/Γ(s/2)` and
`Γ_ℂ(1-s)/Γ_ℂ(s) = (2π)^{-3/2} Γ(1-s)/Γ(s)`. By `Complex.gamma_ratio_fixed_shift_vertical_bound` (shifts `k = 1/2`
and `k = 1`), these are `O(|t|^{3/4})` and `O(|t|^{3/2})` for large `|t|`, so with `r₁ + 2 r₂ = n` the quotient
`γ(1-s)/γ(s)` is `O(|t|^{3n/4})`, while `|s (s+1) ⋯ (s+n)| ≥ |t|^{n+1}`. The integrand is continuous (no pole of
`Γ` meets the line, `1/Γ_ℝ` and `1/Γ_ℂ` are entire) and `O(|t|^{-1-n/4})`, hence dominated by
`K (1 + |t|)^{-(1+n/4)}`, which is integrable.
-/

open Complex MeasureTheory Set Filter NumberField NumberField.InfinitePlace

namespace P246iGint

/-- The point `-1/4 + it`. -/
private noncomputable def L (t : ℝ) : ℂ := ((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * I

private lemma L_re (t : ℝ) : (L t).re = -1 / 4 := by simp [L]

private lemma L_im (t : ℝ) : (L t).im = t := by simp [L]

private lemma L_cont : Continuous L := by unfold L; fun_prop

/-- A complex number with real part in `(-1, 0)` is not a pole of `Γ`. -/
private lemma not_pole {w : ℂ} {a : ℝ} (h : w.re = a) (ha0 : a < 0) (ha1 : -1 < a) : ∀ m : ℕ, w ≠ -m := by
  intro m hm
  have := congrArg Complex.re hm
  rw [h] at this
  simp at this
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0; simp at this; linarith
  · have : (1 : ℝ) ≤ m := by exact_mod_cast h0
    linarith

private lemma GR_ne (t : ℝ) : Gammaℝ (L t) ≠ 0 := by
  rw [Gammaℝ_def]
  refine mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast Real.pi_pos.ne'))) ?_
  exact Complex.Gamma_ne_zero (not_pole (a := -1 / 8) (by simp [L]; norm_num) (by norm_num) (by norm_num))

private lemma GC_ne (t : ℝ) : Gammaℂ (L t) ≠ 0 := by
  rw [Gammaℂ_def]
  have h2π0 : (2 * (Real.pi : ℂ)) ≠ 0 := by
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    exact mul_ne_zero two_ne_zero this
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl h2π0)))
    (Complex.Gamma_ne_zero (not_pole (L_re t) (by norm_num) (by norm_num)))

private lemma GR1_ne (t : ℝ) : Gammaℝ (1 - L t) ≠ 0 :=
  Gammaℝ_ne_zero_of_re_pos (by simp [L_re]; norm_num)

private lemma GC1_ne (t : ℝ) : Gammaℂ (1 - L t) ≠ 0 := by
  rw [Gammaℂ_def]
  have h2π0 : (2 * (Real.pi : ℂ)) ≠ 0 := by
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    exact mul_ne_zero two_ne_zero this
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl h2π0)))
    (Complex.Gamma_ne_zero_of_re_pos (by simp [L_re]; norm_num))

/-- Continuity of `t ↦ Γ(f t)` for a gamma factor whose inverse is entire. -/
private lemma cont_of_inv {Γf : ℂ → ℂ} (hd : Differentiable ℂ (fun s => (Γf s)⁻¹)) {f : ℝ → ℂ}
    (hf : Continuous f) (hne : ∀ t, Γf (f t) ≠ 0) : Continuous (fun t => Γf (f t)) := by
  have := (hd.continuous.comp hf).inv₀ (fun t => inv_ne_zero (hne t))
  exact this.congr (fun t => by simp)

private lemma prod_ne (n : ℕ) (t : ℝ) : ∏ j ∈ Finset.range (n + 1), (L t + (j : ℂ)) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro j _ h
  have := congrArg Complex.re h
  simp [L_re] at this
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · subst h0; simp at this
  · have : (1 : ℝ) ≤ j := by exact_mod_cast h0
    linarith

private lemma norm_prod_ge (n : ℕ) (t : ℝ) : |t| ^ (n + 1) ≤ ‖∏ j ∈ Finset.range (n + 1), (L t + (j : ℂ))‖ := by
  rw [norm_prod]
  calc |t| ^ (n + 1) = ∏ _j ∈ Finset.range (n + 1), |t| := by simp
    _ ≤ ∏ j ∈ Finset.range (n + 1), ‖L t + (j : ℂ)‖ := by
        apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
        intro j _
        have : (L t + (j : ℂ)).im = t := by simp [L_im]
        exact (congrArg abs this).symm.le.trans (abs_im_le_norm _)

private lemma GR_ratio : ∃ A T : ℝ, 0 ≤ A ∧ 1 ≤ T ∧ ∀ t : ℝ, T ≤ |t| →
    ‖Gammaℝ (1 - L t) / Gammaℝ (L t)‖ ≤ A * |t| ^ (3 / 4 : ℝ) := by
  obtain ⟨C, T, hC, hT, h⟩ := Complex.gamma_ratio_fixed_shift_vertical_bound (5 / 8) (-1 / 8) 0 0 (1 / 2)
    (by norm_num)
  refine ⟨Real.pi ^ (-5 / 8 : ℝ) / Real.pi ^ (1 / 8 : ℝ) * C, T, by positivity, hT, fun t ht => ?_⟩
  have hb := h t ((1 - L t) / 2) (L t / 2) ht (by norm_num [L]) (by norm_num [L]) (by norm_num [L] <;> ring)
    (by norm_num [L] <;> ring)
  rw [show (5 / 8 : ℝ) - (-1 / 8) = 3 / 4 by norm_num] at hb
  have e : Gammaℝ (1 - L t) / Gammaℝ (L t) = ((Real.pi : ℂ) ^ (-(1 - L t) / 2) / (Real.pi : ℂ) ^ (-(L t) / 2)) *
      (Complex.Gamma ((1 - L t) / 2) / Complex.Gamma (L t / 2)) := by
    rw [Gammaℝ_def, Gammaℝ_def]; ring
  rw [e, norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
    Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
  have e1 : (-(1 - L t) / 2).re = -5 / 8 := by norm_num [L]
  have e2 : (-(L t) / 2).re = 1 / 8 := by norm_num [L]
  rw [e1, e2, mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

private lemma GC_ratio : ∃ A T : ℝ, 0 ≤ A ∧ 1 ≤ T ∧ ∀ t : ℝ, T ≤ |t| →
    ‖Gammaℂ (1 - L t) / Gammaℂ (L t)‖ ≤ A * (|t| ^ (3 / 4 : ℝ)) ^ 2 := by
  obtain ⟨C, T, hC, hT, h⟩ := Complex.gamma_ratio_fixed_shift_vertical_bound (5 / 4) (-1 / 4) 0 0 1
    (by norm_num)
  have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨(2 * Real.pi) ^ (-5 / 4 : ℝ) / (2 * Real.pi) ^ (1 / 4 : ℝ) * C, T, by positivity, hT,
    fun t ht => ?_⟩
  have hb := h t (1 - L t) (L t) ht (by norm_num [L]) (by norm_num [L]) (by norm_num [L])
    (by norm_num [L])
  have hp : (|t| ^ (3 / 4 : ℝ)) ^ 2 = |t| ^ ((5 / 4 : ℝ) - (-1 / 4)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg t)]; norm_num
  rw [hp]
  have e : Gammaℂ (1 - L t) / Gammaℂ (L t) =
      ((((2 * Real.pi : ℝ) : ℂ)) ^ (-(1 - L t)) / (((2 * Real.pi : ℝ) : ℂ)) ^ (-(L t))) *
      (Complex.Gamma (1 - L t) / Complex.Gamma (L t)) := by
    rw [Gammaℂ_def, Gammaℂ_def]; push_cast; ring
  rw [e, norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos h2π,
    Complex.norm_cpow_eq_rpow_re_of_pos h2π]
  have e1 : (-(1 - L t)).re = -5 / 4 := by norm_num [L]
  have e2 : (-(L t)).re = 1 / 4 := by norm_num [L]
  rw [e1, e2, mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

private lemma phi_eq (r a u : ℝ) (ha : 0 ≤ a) (hu : 0 ≤ u) : a ^ r * (1 + u) ^ (-r) = (a / (1 + u)) ^ r := by
  rw [Real.rpow_neg (by linarith), Real.div_rpow ha (by linarith), div_eq_mul_inv]

end P246iGint

open P246iGint in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246i_gint (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : Module.finrank ℚ K = n) :
    MeasureTheory.Integrable (fun t : ℝ =>
      (Complex.Gammaℝ (1 - (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ nrRealPlaces K *
          Complex.Gammaℂ (1 - (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ nrComplexPlaces K) /
        ((Complex.Gammaℝ (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ nrRealPlaces K *
            Complex.Gammaℂ (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ nrComplexPlaces K) *
          ∏ j ∈ Finset.range (n + 1), (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I + (j : ℂ)))) := by
  set r₁ := nrRealPlaces K
  set r₂ := nrComplexPlaces K
  have hrank : r₁ + 2 * r₂ = n := by rw [← hn]; exact card_add_two_mul_card_eq_rank K
  have hn1 : 1 ≤ n := by rw [← hn]; exact Module.finrank_pos
  -- the integrand, as a function of `t`
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℂ, ∀ t, g t = (Gammaℝ (1 - L t) ^ r₁ * Gammaℂ (1 - L t) ^ r₂) /
      ((Gammaℝ (L t) ^ r₁ * Gammaℂ (L t) ^ r₂) * ∏ j ∈ Finset.range (n + 1), (L t + (j : ℂ))) :=
    ⟨_, fun _ => rfl⟩
  suffices hgi : Integrable g by
    refine hgi.congr (Eventually.of_forall fun t => ?_)
    rw [hg]; rfl
  -- continuity
  have hL1 : Continuous fun t => 1 - L t := continuous_const.sub L_cont
  have hcont : Continuous g := by
    have hnum : Continuous fun t => Gammaℝ (1 - L t) ^ r₁ * Gammaℂ (1 - L t) ^ r₂ :=
      ((cont_of_inv differentiable_Gammaℝ_inv hL1 GR1_ne).pow _).mul
        ((cont_of_inv differentiable_Gammaℂ_inv hL1 GC1_ne).pow _)
    have hden : Continuous fun t => (Gammaℝ (L t) ^ r₁ * Gammaℂ (L t) ^ r₂) *
        ∏ j ∈ Finset.range (n + 1), (L t + (j : ℂ)) :=
      (((cont_of_inv differentiable_Gammaℝ_inv L_cont GR_ne).pow _).mul
        ((cont_of_inv differentiable_Gammaℂ_inv L_cont GC_ne).pow _)).mul
        (continuous_finsetProd _ fun j _ => L_cont.add continuous_const)
    refine (hnum.div hden fun t => ?_).congr (fun t => (hg t).symm)
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (GR_ne t)) (pow_ne_zero _ (GC_ne t))) (prod_ne n t)
  -- the decay
  obtain ⟨A₁, T₁, hA₁, hT₁, h₁⟩ := GR_ratio
  obtain ⟨A₂, T₂, hA₂, hT₂, h₂⟩ := GC_ratio
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = max T₁ T₂ := ⟨_, rfl⟩
  have hT1 : 1 ≤ T := by rw [hTdef]; exact le_trans hT₁ (le_max_left _ _)
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = 1 + (n : ℝ) / 4 := ⟨_, rfl⟩
  have hr1 : 1 < r := by
    rw [hrdef]; have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    linarith
  have hr0 : 0 ≤ r := by linarith
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = A₁ ^ r₁ * A₂ ^ r₂ := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hBdef]; positivity
  have hdecay : ∀ t : ℝ, T ≤ |t| → ‖g t‖ ≤ B * |t| ^ (-r) := by
    intro t ht
    have ht1 : T₁ ≤ |t| := le_trans (le_max_left _ _) (hTdef ▸ ht)
    have ht2 : T₂ ≤ |t| := le_trans (le_max_right _ _) (hTdef ▸ ht)
    have htpos : 0 < |t| := by linarith
    have e : g t = (Gammaℝ (1 - L t) / Gammaℝ (L t)) ^ r₁ * (Gammaℂ (1 - L t) / Gammaℂ (L t)) ^ r₂ /
        ∏ j ∈ Finset.range (n + 1), (L t + (j : ℂ)) := by
      rw [hg, div_pow, div_pow]; ring
    obtain ⟨u, hudef⟩ : ∃ u : ℝ, u = |t| ^ (3 / 4 : ℝ) := ⟨_, rfl⟩
    have hu0 : 0 ≤ u := by rw [hudef]; positivity
    have hnum : ‖(Gammaℝ (1 - L t) / Gammaℝ (L t)) ^ r₁ * (Gammaℂ (1 - L t) / Gammaℂ (L t)) ^ r₂‖ ≤
        B * u ^ n := by
      rw [norm_mul, norm_pow, norm_pow, hBdef, ← hrank, pow_add, pow_mul]
      have a1 := pow_le_pow_left₀ (norm_nonneg _) (hudef ▸ h₁ t ht1) r₁
      have a2 := pow_le_pow_left₀ (norm_nonneg _) (hudef ▸ h₂ t ht2) r₂
      rw [mul_pow] at a1 a2
      calc _ ≤ (A₁ ^ r₁ * u ^ r₁) * (A₂ ^ r₂ * (u ^ 2) ^ r₂) :=
            mul_le_mul a1 a2 (by positivity) (by positivity)
        _ = _ := by ring
    have hden := norm_prod_ge n t
    have hun : u ^ n / |t| ^ (n + 1) = |t| ^ (-r) := by
      rw [hudef, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg t), ← Real.rpow_natCast,
        ← Real.rpow_sub htpos, hrdef]
      congr 1; push_cast; ring
    rw [e, norm_div, ← hun]
    calc _ ≤ B * u ^ n / ‖∏ j ∈ Finset.range (n + 1), (L t + (j : ℂ))‖ := by
          gcongr
      _ ≤ B * u ^ n / |t| ^ (n + 1) := by
          gcongr
      _ = B * (u ^ n / |t| ^ (n + 1)) := by ring
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont.continuousOn (s := Icc (-T) T))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by constructor <;> linarith))
  have hint : Integrable (fun t : ℝ => (B * 2 ^ r + M * (1 + T) ^ r) * (1 + ‖t‖) ^ (-r)) :=
    (integrable_one_add_norm (E := ℝ) (μ := volume) (r := r) (by simp; linarith)).const_mul _
  refine hint.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs t, add_mul, mul_assoc, mul_assoc]
  have h1pos : 0 < 1 + |t| := by positivity
  have hP2 := phi_eq r 2 |t| (by norm_num) (abs_nonneg t)
  have hPT := phi_eq r (1 + T) |t| (by linarith) (abs_nonneg t)
  rw [hP2, hPT]
  have hΦ2 : 0 ≤ (2 / (1 + |t|)) ^ r := by positivity
  have hΦT : 0 ≤ ((1 + T) / (1 + |t|)) ^ r := by positivity
  by_cases ht : T ≤ |t|
  · have hb := hdecay t ht
    have htr : |t| ^ (-r) ≤ (2 / (1 + |t|)) ^ r := by
      rw [Real.rpow_neg (abs_nonneg t), ← Real.inv_rpow (abs_nonneg t)]
      apply Real.rpow_le_rpow (inv_nonneg.2 (abs_nonneg t)) _ hr0
      rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) h1pos]
      linarith
    have := mul_le_mul_of_nonneg_left htr hB0
    nlinarith [mul_nonneg hM0 hΦT]
  · have htI : t ∈ Icc (-T) T := abs_le.mp (le_of_lt (not_le.mp ht))
    have hb := hM t htI
    have hΦ1 : 1 ≤ ((1 + T) / (1 + |t|)) ^ r := by
      apply Real.one_le_rpow _ hr0
      rw [one_le_div h1pos]; linarith [not_le.mp ht]
    nlinarith [mul_le_mul_of_nonneg_left hΦ1 hM0, mul_nonneg hB0 hΦ2]
