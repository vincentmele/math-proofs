/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246i_gdecay`, Prove2Me theorem 924690fa-8fc0-5590-9fde-bbf87dee55f0
  https://prove2.me/theorems/924690fa-8fc0-5590-9fde-bbf87dee55f0
Submission 9abd067b-1f9e-4a5f-930d-128a4f7b2e65 by vincentmele,
  submitted 2026-12-30 08:26 UTC, accepted 2026-12-30 08:28 UTC.
Statement by vincentmele, published 2026-12-30 08:16 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 08:28 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246i_gdecay`;
  19 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Theorems.Thm_Complex_gamma_ratio_fixed_shift_vertical_bound
import Theorems.Thm_Complex_exists_forall_norm_Gamma_le_mul_exp_and_exp_le_mul_norm_Gamma_of_re_mem_Icc_of_one_le_abs_im
import Theorems.Thm_PhragmenLindelof_exists_norm_le_mul_one_add_abs_im_rpow_of_vertical_strip

/-!
# Uniform decay of the gamma kernel in the strip `μ ≤ Re s ≤ -1/4` (`μ = -1/2 - 1/(2n)`)

`f(s) = G(s) (s - 3)` with `G(s) = γ(1-s)/(γ(s) s ⋯ (s+n))` is holomorphic near the closed strip.
* Edges: on `Re s = σ`, the vertical-line gamma-ratio bound gives `|γ(1-s)/γ(s)| ≪ |t|^{n(1/2-σ)}`, so
  `|G| ≪ |t|^{n(1/2-σ)-n-1} ≤ |t|^{-1/2}` (equality of exponents at `σ = μ`), hence `|f| ≪ (1+|t|)^{1/2}`.
* A priori: the two-sided Stirling-type bound for `Γ` in vertical strips gives `|f| ≪ (1+|t|)^N`.
Phragmén–Lindelöf (polynomial form, `α = 1/2`) gives `|f| ≪ (1+|t|)^{1/2}` in the strip, so
`|G(s)| ≤ |f(s)|/|t| ≪ |t|^{-1/2}` for `|t| ≥ 1`.
-/

open Complex MeasureTheory Set Filter Topology NumberField NumberField.InfinitePlace

namespace P246iGdecay

/-- The gamma kernel `γ(1-s) / (γ(s) s (s+1) ⋯ (s+n))`. -/
private noncomputable def G (K : Type) [Field K] [NumberField K] (n : ℕ) (s : ℂ) : ℂ :=
  (Gammaℝ (1 - s) ^ nrRealPlaces K * Gammaℂ (1 - s) ^ nrComplexPlaces K) /
    ((Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K) * ∏ j ∈ Finset.range (n + 1), (s + (j : ℂ)))

/-- A complex number with real part in `(-1, 0)` is not a pole of `Γ`. -/
private lemma not_pole {w : ℂ} (h0 : w.re < 0) (h1 : -1 < w.re) : ∀ m : ℕ, w ≠ -m := by
  intro m hm
  have := congrArg Complex.re hm
  simp at this
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; simp at this; linarith
  · have : (1 : ℝ) ≤ m := by exact_mod_cast h
    linarith

private lemma two_pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
  mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_pos.ne')

private lemma GR_ne_strip {s : ℂ} (h0 : s.re < 0) (h1 : -1 < s.re) : Gammaℝ s ≠ 0 := by
  rw [Gammaℝ_def]
  refine mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast Real.pi_pos.ne'))) ?_
  exact Complex.Gamma_ne_zero (not_pole (by simp; linarith) (by simp; linarith))

private lemma GC_ne_strip {s : ℂ} (h0 : s.re < 0) (h1 : -1 < s.re) : Gammaℂ s ≠ 0 := by
  rw [Gammaℂ_def]
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl two_pi_ne)))
    (Complex.Gamma_ne_zero (not_pole h0 h1))

private lemma GC_ne_pos {s : ℂ} (h : 0 < s.re) : Gammaℂ s ≠ 0 := by
  rw [Gammaℂ_def]
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl two_pi_ne)))
    (Complex.Gamma_ne_zero_of_re_pos h)

private lemma prod_ne_strip (n : ℕ) {s : ℂ} (h0 : s.re < 0) (h1 : -1 < s.re) :
    ∏ j ∈ Finset.range (n + 1), (s + (j : ℂ)) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro j _ h
  have := congrArg Complex.re h
  simp at this
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj; simp at this; linarith
  · have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    linarith

/-- Differentiability of `s ↦ Γf (f s)` for a gamma factor with entire inverse, where it does not vanish. -/
private lemma gdiff {Γf : ℂ → ℂ} (hd : Differentiable ℂ (fun s => (Γf s)⁻¹)) {f : ℂ → ℂ} {s : ℂ}
    (hf : DifferentiableAt ℂ f s) (hne : Γf (f s) ≠ 0) : DifferentiableAt ℂ (fun s => Γf (f s)) s := by
  have := ((hd (f s)).comp s hf).inv (inv_ne_zero hne)
  exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by simp)

private lemma G_diffAt (K : Type) [Field K] [NumberField K] (n : ℕ) {s : ℂ} (h0 : s.re < 0) (h1 : -1 < s.re) :
    DifferentiableAt ℂ (G K n) s := by
  have h1s : 0 < (1 - s).re := by simp; linarith
  have hnum : DifferentiableAt ℂ (fun s : ℂ => Gammaℝ (1 - s) ^ nrRealPlaces K *
      Gammaℂ (1 - s) ^ nrComplexPlaces K) s :=
    ((gdiff differentiable_Gammaℝ_inv (f := fun s => 1 - s) (by fun_prop)
        (Gammaℝ_ne_zero_of_re_pos h1s)).pow _).mul
      ((gdiff differentiable_Gammaℂ_inv (f := fun s => 1 - s) (by fun_prop) (GC_ne_pos h1s)).pow _)
  have hden : DifferentiableAt ℂ (fun s : ℂ => (Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K) *
      ∏ j ∈ Finset.range (n + 1), (s + (j : ℂ))) s :=
    (((gdiff differentiable_Gammaℝ_inv (f := id) differentiableAt_id (GR_ne_strip h0 h1)).pow _).mul
      ((gdiff differentiable_Gammaℂ_inv (f := id) differentiableAt_id (GC_ne_strip h0 h1)).pow _)).mul
      (by fun_prop)
  exact hnum.div hden (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (GR_ne_strip h0 h1))
    (pow_ne_zero _ (GC_ne_strip h0 h1))) (prod_ne_strip n h0 h1))

private lemma GR_ratio_eq (s : ℂ) :
    ‖Gammaℝ (1 - s) / Gammaℝ s‖ = Real.pi ^ (s.re - 1 / 2) * ‖Complex.Gamma ((1 - s) / 2) / Complex.Gamma (s / 2)‖ := by
  have e : Gammaℝ (1 - s) / Gammaℝ s = ((Real.pi : ℂ) ^ (-(1 - s) / 2) / (Real.pi : ℂ) ^ (-s / 2)) *
      (Complex.Gamma ((1 - s) / 2) / Complex.Gamma (s / 2)) := by
    rw [Gammaℝ_def, Gammaℝ_def]; ring
  rw [e, norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
    Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos, ← Real.rpow_sub Real.pi_pos]
  congr 2; simp; ring

private lemma GC_ratio_eq (s : ℂ) :
    ‖Gammaℂ (1 - s) / Gammaℂ s‖ = (2 * Real.pi) ^ (2 * s.re - 1) * ‖Complex.Gamma (1 - s) / Complex.Gamma s‖ := by
  have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
  have e : Gammaℂ (1 - s) / Gammaℂ s = ((((2 * Real.pi : ℝ) : ℂ)) ^ (-(1 - s)) / (((2 * Real.pi : ℝ) : ℂ)) ^ (-s)) *
      (Complex.Gamma (1 - s) / Complex.Gamma s) := by
    rw [Gammaℂ_def, Gammaℂ_def]; push_cast; ring
  rw [e, norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos h2π,
    Complex.norm_cpow_eq_rpow_re_of_pos h2π, ← Real.rpow_sub h2π]
  congr 2; simp; ring

private lemma GR_line (σ : ℝ) : ∃ A T : ℝ, 0 ≤ A ∧ 1 ≤ T ∧ ∀ s : ℂ, s.re = σ → T ≤ |s.im| →
    ‖Gammaℝ (1 - s) / Gammaℝ s‖ ≤ A * |s.im| ^ (1 / 2 - σ) := by
  obtain ⟨C, T, hC, hT, h⟩ := Complex.gamma_ratio_fixed_shift_vertical_bound ((1 - σ) / 2) (σ / 2) 0 0 (1 / 2)
    (by norm_num)
  refine ⟨Real.pi ^ (σ - 1 / 2) * C, T, by positivity, hT, fun s hs ht => ?_⟩
  have hb := h s.im ((1 - s) / 2) (s / 2) ht (by simp [hs]) (by simp [hs]) (by simp <;> ring)
    (by simp <;> ring)
  rw [show (1 - σ) / 2 - σ / 2 = 1 / 2 - σ by ring] at hb
  rw [GR_ratio_eq, hs, mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

private lemma GC_line (σ : ℝ) : ∃ A T : ℝ, 0 ≤ A ∧ 1 ≤ T ∧ ∀ s : ℂ, s.re = σ → T ≤ |s.im| →
    ‖Gammaℂ (1 - s) / Gammaℂ s‖ ≤ A * (|s.im| ^ (1 / 2 - σ)) ^ 2 := by
  obtain ⟨C, T, hC, hT, h⟩ := Complex.gamma_ratio_fixed_shift_vertical_bound (1 - σ) σ 0 0 1 (by norm_num)
  refine ⟨(2 * Real.pi) ^ (2 * σ - 1) * C, T, by positivity, hT, fun s hs ht => ?_⟩
  have hb := h s.im (1 - s) s ht (by simp [hs]) hs (by simp) (by simp)
  have hp : (|s.im| ^ (1 / 2 - σ)) ^ 2 = |s.im| ^ ((1 - σ) - σ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]; congr 1; push_cast; ring
  rw [hp, GC_ratio_eq, hs, mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

private lemma norm_prod_ge (n : ℕ) (s : ℂ) : |s.im| ^ (n + 1) ≤ ‖∏ j ∈ Finset.range (n + 1), (s + (j : ℂ))‖ := by
  rw [norm_prod]
  calc |s.im| ^ (n + 1) = ∏ _j ∈ Finset.range (n + 1), |s.im| := by simp
    _ ≤ ∏ j ∈ Finset.range (n + 1), ‖s + (j : ℂ)‖ := by
        apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
        intro j _
        have : (s + (j : ℂ)).im = s.im := by simp
        exact (congrArg abs this).symm.le.trans (abs_im_le_norm _)

private lemma G_split (K : Type) [Field K] [NumberField K] (n : ℕ) (s : ℂ) :
    G K n s = (Gammaℝ (1 - s) / Gammaℝ s) ^ nrRealPlaces K * (Gammaℂ (1 - s) / Gammaℂ s) ^ nrComplexPlaces K /
      ∏ j ∈ Finset.range (n + 1), (s + (j : ℂ)) := by
  unfold G; rw [div_pow, div_pow]; ring

/-- `|t|^{-1/2} (1 + |t|) ≤ 2 (1+|t|)^{1/2}` and `(1+|t|)^{1/2} ≤ 2 |t|^{1/2}` for `|t| ≥ 1`. -/
private lemma sqrt_aux {x : ℝ} (hx : 1 ≤ x) :
    x ^ (-(1 / 2 : ℝ)) * (1 + x) ≤ 2 * (1 + x) ^ (1 / 2 : ℝ) ∧ (1 + x) ^ (1 / 2 : ℝ) ≤ 2 * x ^ (1 / 2 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have h2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (show (1 / 2 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have hb : (1 + x) ^ (1 / 2 : ℝ) ≤ 2 * x ^ (1 / 2 : ℝ) := by
    calc (1 + x) ^ (1 / 2 : ℝ) ≤ (2 * x) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      _ = 2 ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) := Real.mul_rpow (by norm_num) hx0.le
      _ ≤ 2 * x ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right h2 (by positivity)
  refine ⟨?_, hb⟩
  have hsq : (1 + x) = (1 + x) ^ (1 / 2 : ℝ) * (1 + x) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add (by linarith)]; norm_num
  have hxx : x ^ (-(1 / 2 : ℝ)) * x ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hx0]; norm_num
  calc x ^ (-(1 / 2 : ℝ)) * (1 + x) = x ^ (-(1 / 2 : ℝ)) * (1 + x) ^ (1 / 2 : ℝ) * (1 + x) ^ (1 / 2 : ℝ) := by
        rw [mul_assoc, ← hsq]
    _ ≤ x ^ (-(1 / 2 : ℝ)) * (2 * x ^ (1 / 2 : ℝ)) * (1 + x) ^ (1 / 2 : ℝ) := by gcongr
    _ = 2 * (1 + x) ^ (1 / 2 : ℝ) := by rw [mul_left_comm, hxx, mul_one]

set_option maxHeartbeats 1000000 in
/-- Edge bound on `Re s = σ`, for `-1 < σ < 0` with `n (1/2 - σ) - (n+1) ≤ -1/2`. -/
private lemma edge (K : Type) [Field K] [NumberField K] (n : ℕ) (hrank : nrRealPlaces K + 2 * nrComplexPlaces K = n)
    {σ : ℝ} (hσ0 : σ < 0) (hσ1 : -1 < σ) (he : (n : ℝ) * (1 / 2 - σ) - (n + 1) ≤ -1 / 2) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, ‖G K n ((σ : ℂ) + (t : ℂ) * I) * (((σ : ℂ) + (t : ℂ) * I) - 3)‖ ≤
      M * (1 + |t|) ^ (1 / 2 : ℝ) := by
  set r₁ := nrRealPlaces K
  set r₂ := nrComplexPlaces K
  have hL : Continuous fun t : ℝ => (σ : ℂ) + (t : ℂ) * I := by fun_prop
  have hre : ∀ t : ℝ, ((σ : ℂ) + (t : ℂ) * I).re = σ := fun t => by simp
  have him : ∀ t : ℝ, ((σ : ℂ) + (t : ℂ) * I).im = t := fun t => by simp
  have hcont : Continuous fun t : ℝ => G K n ((σ : ℂ) + (t : ℂ) * I) * (((σ : ℂ) + (t : ℂ) * I) - 3) := by
    refine Continuous.mul (continuous_iff_continuousAt.2 fun t => ?_) (hL.sub continuous_const)
    exact (G_diffAt K n (by rw [hre]; exact hσ0) (by rw [hre]; exact hσ1)).continuousAt.comp hL.continuousAt
  obtain ⟨A₁, T₁, hA₁, hT₁, h₁⟩ := GR_line σ
  obtain ⟨A₂, T₂, hA₂, hT₂, h₂⟩ := GC_line σ
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = max T₁ T₂ := ⟨_, rfl⟩
  have hT1 : 1 ≤ T := by rw [hTdef]; exact le_trans hT₁ (le_max_left _ _)
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont.continuousOn (s := Icc (-T) T))
  have hM₀0 : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0 (by constructor <;> linarith))
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = A₁ ^ r₁ * A₂ ^ r₂ := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hBdef]; positivity
  refine ⟨8 * B + M₀, by positivity, fun t => ?_⟩
  have hv1 : 1 ≤ (1 + |t|) ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith [abs_nonneg t]) (by norm_num)
  by_cases ht : T ≤ |t|
  · have ht1 : T₁ ≤ |t| := le_trans (le_max_left _ _) (hTdef ▸ ht)
    have ht2 : T₂ ≤ |t| := le_trans (le_max_right _ _) (hTdef ▸ ht)
    have htpos : 0 < |t| := by linarith
    have htg1 : 1 ≤ |t| := by linarith
    set s : ℂ := (σ : ℂ) + (t : ℂ) * I with hs
    obtain ⟨u, hudef⟩ : ∃ u : ℝ, u = |t| ^ (1 / 2 - σ) := ⟨_, rfl⟩
    have hu0 : 0 ≤ u := by rw [hudef]; positivity
    have a1 := pow_le_pow_left₀ (norm_nonneg _) (h₁ s (hre t) (by rw [him]; exact ht1)) r₁
    have a2 := pow_le_pow_left₀ (norm_nonneg _) (h₂ s (hre t) (by rw [him]; exact ht2)) r₂
    rw [him, ← hudef, mul_pow] at a1 a2
    have hnum : ‖(Gammaℝ (1 - s) / Gammaℝ s) ^ r₁ * (Gammaℂ (1 - s) / Gammaℂ s) ^ r₂‖ ≤ B * u ^ n := by
      rw [norm_mul, norm_pow, norm_pow, hBdef, ← hrank, pow_add, pow_mul]
      calc _ ≤ (A₁ ^ r₁ * u ^ r₁) * (A₂ ^ r₂ * (u ^ 2) ^ r₂) := mul_le_mul a1 a2 (by positivity) (by positivity)
        _ = _ := by ring
    have hden := norm_prod_ge n s
    rw [him] at hden
    have hG : ‖G K n s‖ ≤ B * |t| ^ (-(1 / 2 : ℝ)) := by
      rw [G_split, norm_div]
      have hexp : u ^ n / |t| ^ (n + 1) ≤ |t| ^ (-(1 / 2 : ℝ)) := by
        rw [hudef, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg t), ← Real.rpow_natCast,
          ← Real.rpow_sub htpos]
        apply Real.rpow_le_rpow_of_exponent_le htg1
        push_cast; linarith
      calc _ ≤ B * u ^ n / ‖∏ j ∈ Finset.range (n + 1), (s + (j : ℂ))‖ := by gcongr
        _ ≤ B * u ^ n / |t| ^ (n + 1) := by gcongr
        _ = B * (u ^ n / |t| ^ (n + 1)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hexp hB0
    have hs3 : ‖s - 3‖ ≤ 4 * (1 + |t|) := by
      have := Complex.norm_le_abs_re_add_abs_im (s - 3)
      rw [Complex.sub_re, hre, Complex.sub_im, him] at this
      have h3 : |σ - (3 : ℂ).re| ≤ 4 := by
        rw [show (3 : ℂ).re = 3 by norm_num, abs_le]; constructor <;> linarith
      have h4 : |t - (3 : ℂ).im| = |t| := by rw [show (3 : ℂ).im = 0 by norm_num, sub_zero]
      rw [h4] at this; linarith [abs_nonneg t]
    have hsq := (sqrt_aux htg1).1
    rw [norm_mul]
    calc ‖G K n s‖ * ‖s - 3‖ ≤ (B * |t| ^ (-(1 / 2 : ℝ))) * (4 * (1 + |t|)) :=
          mul_le_mul hG hs3 (norm_nonneg _) (mul_nonneg hB0 (Real.rpow_nonneg (abs_nonneg t) _))
      _ = 4 * B * (|t| ^ (-(1 / 2 : ℝ)) * (1 + |t|)) := by ring
      _ ≤ 4 * B * (2 * (1 + |t|) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hsq (mul_nonneg (by norm_num) hB0)
      _ ≤ (8 * B + M₀) * (1 + |t|) ^ (1 / 2 : ℝ) := by
          have hX : (0 : ℝ) ≤ (1 + |t|) ^ (1 / 2 : ℝ) := le_trans zero_le_one hv1
          have := mul_nonneg hM₀0 hX
          linarith
  · have htI : t ∈ Icc (-T) T := abs_le.mp (le_of_lt (not_le.mp ht))
    have hb := hM₀ t htI
    have h1 := mul_le_mul_of_nonneg_left hv1 hM₀0
    have h2 := mul_nonneg (by positivity : (0 : ℝ) ≤ 8 * B) (le_trans zero_le_one hv1)
    linarith

/-- `‖Γ(w₁)/Γ(w₂)‖ ≤ A² (1+Y)^{2N}` when both imaginary parts have modulus `Y ≥ 1` (two-sided bound). -/
private lemma ratio_le {A : ℝ} {N : ℕ}
    (hAN : ∀ w : ℂ, -1 ≤ w.re → w.re ≤ 2 → 1 ≤ |w.im| →
      ‖Complex.Gamma w‖ ≤ A * (1 + |w.im|) ^ N * Real.exp (-(Real.pi / 2) * |w.im|) ∧
        Real.exp (-(Real.pi / 2) * |w.im|) ≤ A * (1 + |w.im|) ^ N * ‖Complex.Gamma w‖)
    {w₁ w₂ : ℂ} {Y : ℝ} (h1a : -1 ≤ w₁.re) (h1b : w₁.re ≤ 2) (h2a : -1 ≤ w₂.re) (h2b : w₂.re ≤ 2)
    (hY : 1 ≤ Y) (hy1 : |w₁.im| = Y) (hy2 : |w₂.im| = Y) :
    ‖Complex.Gamma w₁ / Complex.Gamma w₂‖ ≤ A ^ 2 * (1 + Y) ^ (2 * N) := by
  obtain ⟨hu, -⟩ := hAN w₁ h1a h1b (by rw [hy1]; exact hY)
  obtain ⟨-, hl⟩ := hAN w₂ h2a h2b (by rw [hy2]; exact hY)
  rw [hy1] at hu; rw [hy2] at hl
  have hE := Real.exp_pos (-(Real.pi / 2) * Y)
  have hP : 0 < A * (1 + Y) ^ N * ‖Complex.Gamma w₂‖ := lt_of_lt_of_le hE hl
  have hg2 : 0 < ‖Complex.Gamma w₂‖ := by
    rcases (norm_nonneg (Complex.Gamma w₂)).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hP; exact absurd hP (lt_irrefl 0)
  have hA : 0 < A * (1 + Y) ^ N := by
    by_contra hneg; push Not at hneg
    have := mul_nonpos_of_nonpos_of_nonneg hneg hg2.le
    linarith
  rw [norm_div, div_le_iff₀ hg2]
  calc ‖Complex.Gamma w₁‖ ≤ A * (1 + Y) ^ N * Real.exp (-(Real.pi / 2) * Y) := hu
    _ ≤ A * (1 + Y) ^ N * (A * (1 + Y) ^ N * ‖Complex.Gamma w₂‖) := mul_le_mul_of_nonneg_left hl hA.le
    _ = A ^ 2 * (1 + Y) ^ (2 * N) * ‖Complex.Gamma w₂‖ := by ring

/-- A priori polynomial growth of `G(s) (s - 3)` in the strip `a < Re s < b`, `-1 < a ≤ b < 0`. -/
private lemma apriori (K : Type) [Field K] [NumberField K] (n : ℕ) {a b : ℝ} (ha : -1 < a) (hb : b < 0) :
    ∃ B : ℝ, ∀ z : ℂ, a < z.re → z.re < b → ‖G K n z * (z - 3)‖ ≤ Real.exp (B * Real.exp (1 * |z.im|)) := by
  set r₁ := nrRealPlaces K
  set r₂ := nrComplexPlaces K
  obtain ⟨A, N, hAN⟩ :=
    Complex.exists_forall_norm_Gamma_le_mul_exp_and_exp_le_mul_norm_Gamma_of_re_mem_Icc_of_one_le_abs_im (-1) 2
  have hcomp : IsCompact (Set.Icc a b ×ℂ Set.Icc (-2 : ℝ) 2) := isCompact_Icc.reProdIm isCompact_Icc
  have hcont : ContinuousOn (fun z => G K n z * (z - 3)) (Set.Icc a b ×ℂ Set.Icc (-2 : ℝ) 2) := by
    intro z hz
    have h1 := (Complex.mem_reProdIm.mp hz).1
    exact ((G_diffAt K n (by linarith [h1.2]) (by linarith [h1.1])).continuousAt.mul
      (continuousAt_id.sub continuousAt_const)).continuousWithinAt
  obtain ⟨M₁, hM₁⟩ := hcomp.exists_bound_of_continuousOn hcont
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 4 * (A ^ 2) ^ (r₁ + r₂) := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = 2 * N * (r₁ + r₂) + 1 := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; exact mul_nonneg (by norm_num) (pow_nonneg (sq_nonneg A) _)
  have hbig : ∀ z : ℂ, a < z.re → z.re < b → 2 ≤ |z.im| → ‖G K n z * (z - 3)‖ ≤ Q * (1 + |z.im|) ^ k := by
    intro z h1 h2 h3
    set y := |z.im| with hy
    have hy0 : 0 ≤ y := abs_nonneg _
    have hx0 : z.re < 0 := by linarith
    have hx1 : -1 < z.re := by linarith
    have hY : 1 ≤ y / 2 := by linarith
    have hR : ‖Gammaℝ (1 - z) / Gammaℝ z‖ ≤ A ^ 2 * (1 + y) ^ (2 * N) := by
      rw [GR_ratio_eq]
      have hpi : Real.pi ^ (z.re - 1 / 2) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by linarith)
      have hr := ratio_le hAN (w₁ := (1 - z) / 2) (w₂ := z / 2) (Y := y / 2) (by simp; linarith)
        (by simp; linarith) (by simp; linarith) (by simp; linarith) hY
        (by simp [hy, abs_div]) (by simp [hy, abs_div])
      have hmono : (1 + y / 2) ^ (2 * N) ≤ (1 + y) ^ (2 * N) := pow_le_pow_left₀ (by linarith) (by linarith) _
      have hA2 : 0 ≤ A ^ 2 := sq_nonneg A
      calc Real.pi ^ (z.re - 1 / 2) * ‖Complex.Gamma ((1 - z) / 2) / Complex.Gamma (z / 2)‖
          ≤ 1 * (A ^ 2 * (1 + y / 2) ^ (2 * N)) := mul_le_mul hpi hr (norm_nonneg _) zero_le_one
        _ ≤ A ^ 2 * (1 + y) ^ (2 * N) := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hmono hA2
    have hC : ‖Gammaℂ (1 - z) / Gammaℂ z‖ ≤ A ^ 2 * (1 + y) ^ (2 * N) := by
      rw [GC_ratio_eq]
      have hpi : (2 * Real.pi) ^ (2 * z.re - 1) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by linarith)
      have hr := ratio_le hAN (w₁ := 1 - z) (w₂ := z) (Y := y) (by simp; linarith) (by simp; linarith)
        (by linarith) (by linarith) (by linarith) (by simp [hy]) rfl
      calc (2 * Real.pi) ^ (2 * z.re - 1) * ‖Complex.Gamma (1 - z) / Complex.Gamma z‖
          ≤ 1 * (A ^ 2 * (1 + y) ^ (2 * N)) := mul_le_mul hpi hr (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    have hden : 1 ≤ ‖∏ j ∈ Finset.range (n + 1), (z + (j : ℂ))‖ :=
      le_trans (one_le_pow₀ (by linarith)) (norm_prod_ge n z)
    have hs3 : ‖z - 3‖ ≤ 4 * (1 + y) := by
      have := Complex.norm_le_abs_re_add_abs_im (z - 3)
      have h3' : |(z - 3).re| ≤ 4 := by
        rw [Complex.sub_re, show (3 : ℂ).re = 3 by norm_num, abs_le]; constructor <;> linarith
      have h4 : |(z - 3).im| = y := by rw [Complex.sub_im, show (3 : ℂ).im = 0 by norm_num, sub_zero]
      linarith
    have hGb : ‖G K n z‖ ≤ (A ^ 2) ^ (r₁ + r₂) * (1 + y) ^ (2 * N * (r₁ + r₂)) := by
      rw [G_split, norm_div, norm_mul, norm_pow, norm_pow]
      have a1 := pow_le_pow_left₀ (norm_nonneg _) hR r₁
      have a2 := pow_le_pow_left₀ (norm_nonneg _) hC r₂
      have hnum : ‖Gammaℝ (1 - z) / Gammaℝ z‖ ^ r₁ * ‖Gammaℂ (1 - z) / Gammaℂ z‖ ^ r₂ ≤
          (A ^ 2) ^ (r₁ + r₂) * (1 + y) ^ (2 * N * (r₁ + r₂)) := by
        calc _ ≤ (A ^ 2 * (1 + y) ^ (2 * N)) ^ r₁ * (A ^ 2 * (1 + y) ^ (2 * N)) ^ r₂ :=
              mul_le_mul a1 a2 (pow_nonneg (norm_nonneg _) _)
                (pow_nonneg (mul_nonneg (sq_nonneg A) (pow_nonneg (by linarith) _)) _)
          _ = _ := by rw [← pow_add, mul_pow]; ring
      exact (div_le_self (mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _))
        hden).trans hnum
    rw [norm_mul, hk, pow_succ, hQ]
    calc ‖G K n z‖ * ‖z - 3‖ ≤ ((A ^ 2) ^ (r₁ + r₂) * (1 + y) ^ (2 * N * (r₁ + r₂))) * (4 * (1 + y)) :=
          mul_le_mul hGb hs3 (norm_nonneg _)
            (mul_nonneg (pow_nonneg (sq_nonneg A) _) (pow_nonneg (by linarith) _))
      _ = _ := by ring
  refine ⟨|M₁| + Q * k.factorial * Real.exp 1, fun z h1 h2 => ?_⟩
  set y := |z.im| with hy
  have hy0 : 0 ≤ y := abs_nonneg _
  have hey : 1 ≤ Real.exp y := Real.one_le_exp hy0
  have hfac : (1 + y) ^ k ≤ k.factorial * (Real.exp 1 * Real.exp y) := by
    have := Real.pow_div_factorial_le_exp (x := 1 + y) (by linarith) k
    rw [div_le_iff₀ (by exact_mod_cast Nat.factorial_pos k : (0 : ℝ) < k.factorial), Real.exp_add] at this
    linarith
  have hbound : ‖G K n z * (z - 3)‖ ≤ (|M₁| + Q * k.factorial * Real.exp 1) * Real.exp y := by
    have hQf : 0 ≤ Q * k.factorial * Real.exp 1 :=
      mul_nonneg (mul_nonneg hQ0 (Nat.cast_nonneg _)) (Real.exp_pos 1).le
    by_cases h3 : 2 ≤ y
    · have := hbig z h1 h2 h3
      have h5 : Q * (1 + y) ^ k ≤ Q * (k.factorial * (Real.exp 1 * Real.exp y)) :=
        mul_le_mul_of_nonneg_left hfac hQ0
      have h6 : 0 ≤ |M₁| * Real.exp y := mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
      linarith
    · have hz : z ∈ Set.Icc a b ×ℂ Set.Icc (-2 : ℝ) 2 := by
        refine Complex.mem_reProdIm.mpr ⟨⟨h1.le, h2.le⟩, ?_⟩
        have := abs_le.mp (le_of_lt (not_le.mp h3)); exact ⟨this.1, this.2⟩
      have := (hM₁ z hz).trans (le_abs_self M₁)
      have h6 : |M₁| ≤ |M₁| * Real.exp y := le_mul_of_one_le_right (abs_nonneg _) hey
      have h7 : 0 ≤ Q * k.factorial * Real.exp 1 * Real.exp y := mul_nonneg hQf (Real.exp_pos _).le
      linarith
  rw [one_mul]
  calc _ ≤ _ := hbound
    _ ≤ Real.exp ((|M₁| + Q * k.factorial * Real.exp 1) * Real.exp y) := by
        have := Real.add_one_le_exp ((|M₁| + Q * k.factorial * Real.exp 1) * Real.exp y)
        linarith

end P246iGdecay

open P246iGdecay in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246i_gdecay (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : Module.finrank ℚ K = n)
    (hn2 : 2 ≤ n) :
    ∃ C : ℝ, ∀ s : ℂ, (-1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) ≤ s.re → s.re ≤ -1 / 4 → 1 ≤ |s.im| →
      ‖(Complex.Gammaℝ (1 - s) ^ nrRealPlaces K * Complex.Gammaℂ (1 - s) ^ nrComplexPlaces K) /
          ((Complex.Gammaℝ s ^ nrRealPlaces K * Complex.Gammaℂ s ^ nrComplexPlaces K) *
            ∏ j ∈ Finset.range (n + 1), (s + (j : ℂ)))‖ ≤ C * |s.im| ^ (-(1 / 2 : ℝ)) := by
  have hrank : nrRealPlaces K + 2 * nrComplexPlaces K = n := by
    rw [← hn]; exact card_add_two_mul_card_eq_rank K
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = -1 / 2 - 1 / (2 * (n : ℝ)) := ⟨_, rfl⟩
  have hinv : 0 < 1 / (2 * (n : ℝ)) ∧ 1 / (2 * (n : ℝ)) ≤ 1 / 4 := by
    constructor
    · positivity
    · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hμ1 : -1 < μ := by rw [hμ]; linarith [hinv.2]
  have hμc : μ < -1 / 4 := by rw [hμ]; linarith [hinv.1]
  have heμ : (n : ℝ) * (1 / 2 - μ) - (n + 1) ≤ -1 / 2 := by
    have : (n : ℝ) * (1 / 2 - μ) = n + 1 / 2 := by
      rw [hμ]; field_simp; ring
    linarith
  have hec : (n : ℝ) * (1 / 2 - (-1 / 4)) - (n + 1) ≤ -1 / 2 := by linarith
  obtain ⟨M₁, hM₁0, hM₁⟩ := edge K n hrank (σ := μ) (by linarith) hμ1 heμ
  obtain ⟨M₂, hM₂0, hM₂⟩ := edge K n hrank (σ := -1 / 4) (by norm_num) (by norm_num) hec
  obtain ⟨Bap, hBap⟩ := apriori K n hμ1 (by norm_num : (-1 / 4 : ℝ) < 0) (a := μ)
  obtain ⟨Cpl, hCpl, hPL⟩ :=
    PhragmenLindelof.exists_norm_le_mul_one_add_abs_im_rpow_of_vertical_strip μ (-1 / 4) (1 / 2) hμc (by norm_num)
  have hM0 : 0 ≤ M₁ + M₂ := by linarith
  have hDC : DiffContOnCl ℂ (fun z => G K n z * (z - 3)) (Complex.re ⁻¹' Set.Ioo μ (-1 / 4)) := by
    apply DifferentiableOn.diffContOnCl
    rw [Complex.closure_preimage_re, closure_Ioo hμc.ne]
    intro z hz
    exact ((G_diffAt K n (by linarith [hz.2]) (by linarith [hz.1])).mul
      (differentiableAt_id.sub (differentiableAt_const _))).differentiableWithinAt
  have hc1 : (1 : ℝ) < Real.pi / (-1 / 4 - μ) := by
    rw [lt_div_iff₀ (by linarith)]; linarith [Real.pi_gt_three, hinv.2]
  have hedge : ∀ σ : ℝ, ∀ M : ℝ, (∀ t : ℝ, ‖G K n ((σ : ℂ) + (t : ℂ) * I) * (((σ : ℂ) + (t : ℂ) * I) - 3)‖ ≤
      M * (1 + |t|) ^ (1 / 2 : ℝ)) → ∀ z : ℂ, z.re = σ → ‖G K n z * (z - 3)‖ ≤ M * (1 + |z.im|) ^ (1 / 2 : ℝ) := by
    intro σ M h z hz
    have hzL : z = (σ : ℂ) + (z.im : ℂ) * I := by apply Complex.ext <;> simp [hz]
    have := h z.im
    rw [← hzL] at this
    exact this
  have hl := hedge μ (M₁ + M₂) (fun t => (hM₁ t).trans (mul_le_mul_of_nonneg_right (by linarith)
    (Real.rpow_nonneg (by linarith [abs_nonneg t]) _)))
  have hr := hedge (-1 / 4) (M₁ + M₂) (fun t => (hM₂ t).trans (mul_le_mul_of_nonneg_right (by linarith)
    (Real.rpow_nonneg (by linarith [abs_nonneg t]) _)))
  have hall := hPL (fun z => G K n z * (z - 3)) (M₁ + M₂) hM0 hDC ⟨1, hc1, Bap, hBap⟩ hl
    (by simpa using hr)
  refine ⟨2 * Cpl * (M₁ + M₂), fun s h1 h2 h3 => ?_⟩
  show ‖G K n s‖ ≤ _
  have hf := hall s (by rw [← hμ] at h1; exact h1) h2
  have htpos : 0 < |s.im| := by linarith
  have hs3 : |s.im| ≤ ‖s - 3‖ := by
    have := abs_im_le_norm (s - 3)
    rwa [Complex.sub_im, show (3 : ℂ).im = 0 by norm_num, sub_zero] at this
  have hG : ‖G K n s‖ * |s.im| ≤ Cpl * (M₁ + M₂) * (1 + |s.im|) ^ (1 / 2 : ℝ) := by
    rw [norm_mul] at hf
    exact le_trans (mul_le_mul_of_nonneg_left hs3 (norm_nonneg _)) hf
  have hsq := (sqrt_aux h3).2
  have hpow : |s.im| ^ (1 / 2 : ℝ) = |s.im| ^ (-(1 / 2 : ℝ)) * |s.im| := by
    rw [show |s.im| ^ (-(1 / 2 : ℝ)) * |s.im| = |s.im| ^ (-(1 / 2 : ℝ)) * |s.im| ^ (1 : ℝ) by rw [Real.rpow_one],
      ← Real.rpow_add htpos]; norm_num
  have hCM : 0 ≤ Cpl * (M₁ + M₂) := mul_nonneg hCpl.le hM0
  rw [← mul_le_mul_iff_of_pos_right htpos]
  calc ‖G K n s‖ * |s.im| ≤ Cpl * (M₁ + M₂) * (1 + |s.im|) ^ (1 / 2 : ℝ) := hG
    _ ≤ Cpl * (M₁ + M₂) * (2 * |s.im| ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hsq hCM
    _ = 2 * Cpl * (M₁ + M₂) * |s.im| ^ (-(1 / 2 : ℝ)) * |s.im| := by rw [hpow]; ring
