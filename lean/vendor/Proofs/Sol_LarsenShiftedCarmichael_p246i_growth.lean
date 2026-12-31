/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246i_growth`, Prove2Me theorem 93015652-6bc2-54ef-82ce-cf1b2386b6d3
  https://prove2.me/theorems/93015652-6bc2-54ef-82ce-cf1b2386b6d3
Submission 882969b1-37f7-4d20-8737-68e1f393324b by vincentmele,
  submitted 2026-12-30 07:55 UTC, accepted 2026-12-30 07:57 UTC.
Statement by vincentmele, published 2026-12-30 07:35 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 07:57 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246i_growth`;
  18 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Theorems.Thm_NumberField_exists_norm_sub_one_mul_dedekindZeta_continuation_le_mul_exp_mul_im_sq
import Theorems.Thm_PhragmenLindelof_exists_norm_le_mul_one_add_abs_im_rpow_of_vertical_strip
import Theorems.Thm_Complex_gamma_ratio_fixed_shift_vertical_bound
import Theorems.Thm_LarsenShiftedCarmichael_p246i_contin

/-!
# Polynomial growth of `(s-1) ζ_K` in the strip `-1/4 ≤ Re s ≤ 2`

`R` is Hecke's continuation (identity theorem against `p246i_contin`), so it satisfies the functional equation.
* On `Re s = 2`: `|R(s)| ≤ |s - 1| ζ_K(2) ≤ ζ_K(2) (1 + |t|)`.
* On `Re s = -1/4`: `R(s) = (s-1) D^{1/2-s} γ(1-s)/γ(s) ζ_K(1-s)` with `Re (1-s) = 5/4`, and
  `|γ(1-s)/γ(s)| ≪ (1+|t|)^{3n/4}` (vertical-line gamma-ratio bound, `r₁ + 2 r₂ = n`), so
  `|R(s)| ≪ (1+|t|)^{1+3n/4} ≤ (1+|t|)^{n+3/4}`.
* A priori, `|R(s)| ≤ B e^{C t²}` in the strip (Gaussian growth bound), which is below `exp(B' e^{|t|})`.
Phragmén–Lindelöf in the strip (polynomial form) gives `|R(s)| ≪ (1+|t|)^{n+3/4} ≤ 2^{n+3/4} |t|^{n+3/4}`.
-/

open Complex MeasureTheory Set Filter NumberField NumberField.InfinitePlace nonZeroDivisors Topology

namespace P246iGrowth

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

variable (K : Type) [Field K] [NumberField K]

/-- The ideals of norm at most `M`, counted by norm. -/
private lemma card_le_eq_sum (M : ℕ) :
    Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ M} =
      ∑ m ∈ Finset.Icc 1 M, Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} := by
  rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
    show Finset.Icc 1 M = Finset.Ioc 0 M from Finset.Icc_succ_left_eq_Ioc _ _,
    show 1 = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = 0} by simp [Ideal.absNorm_eq_zero_iff],
    Finset.sum_Ioc_add_eq_sum_Icc (M.zero_le),
    ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ ↦ Ideal.finite_setOfPred_absNorm_eq k)]
  simp [Set.coe_eq_subtype]

/-- The Dirichlet series of `τ` converges absolutely on `Re s > 1`. -/
private lemma summable_tau {c : ℝ} (hc : 1 < c) :
    Summable fun m : ℕ => ‖LSeries.term (fun m => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} : ℂ))
      (c : ℂ) m‖ := by
  have hO : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = k} : ℝ))
      =O[Filter.atTop] fun n ↦ (n : ℝ) ^ (1 : ℝ) := by
    have ht := (Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop
    have hb : ∀ᶠ n : ℕ in Filter.atTop, (Nat.card {I : (Ideal (𝓞 K))⁰ //
        Ideal.absNorm (I : Ideal (𝓞 K)) ≤ ((n : ℕ) : ℝ)} : ℝ) / (n : ℝ) ≤ dedekindZeta_residue K + 1 := by
      have := ht.eventually (Iio_mem_nhds (lt_add_one (dedekindZeta_residue K)))
      filter_upwards [this] with n hn using hn.le
    refine Asymptotics.IsBigO.of_bound (dedekindZeta_residue K + 1) ?_
    filter_upwards [hb, Filter.eventually_gt_atTop 0] with n hn hn0
    have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity),
      abs_of_nonneg hn0'.le]
    have he : (Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ ((n : ℕ) : ℝ)} : ℝ) =
        ∑ k ∈ Finset.Icc 1 n, (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = k} : ℝ) := by
      rw [← Nat.cast_sum, ← card_le_eq_sum]
      congr 1
      exact Nat.card_congr (Equiv.subtypeEquivRight fun I => by
        rw [Nat.cast_le])
    rw [he] at hn
    rwa [div_le_iff₀ hn0'] at hn
  have hs := LSeriesSummable_of_sum_norm_bigO_and_nonneg (s := (c : ℂ)) hO (fun _ => by positivity)
    zero_le_one (by simpa using hc)
  have : Summable (LSeries.term (fun m => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} : ℂ)) (c : ℂ)) := by
    exact hs
  exact this.norm

/-- `|ζ_K(w)| ≤ ∑ τ_m m^{-σ}` for `Re w = σ > 1`. -/
private lemma norm_zeta_le {σ : ℝ} (hσ : 1 < σ) (w : ℂ) (hw : w.re = σ) :
    ‖dedekindZeta K w‖ ≤ ∑' m, ‖LSeries.term (fun m => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} : ℂ))
      (σ : ℂ) m‖ := by
  have e : ∀ m, ‖LSeries.term (fun m => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} : ℂ)) w m‖ =
      ‖LSeries.term (fun m => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} : ℂ)) (σ : ℂ) m‖ :=
    fun m => by rw [LSeries.norm_term_eq, LSeries.norm_term_eq, hw, Complex.ofReal_re]
  have hs := (summable_tau K hσ).congr (fun m => (e m).symm)
  calc ‖dedekindZeta K w‖ = ‖∑' m, LSeries.term
        (fun m => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} : ℂ)) w m‖ := rfl
    _ ≤ ∑' m, ‖LSeries.term (fun m => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} : ℂ)) w m‖ :=
        norm_tsum_le_tsum_norm hs
    _ = _ := tsum_congr e

/-- The gamma ratio of the functional equation on `Re s = -1/4`: `≪ ((1+|t|)^{3/4})^n`. -/
private lemma gamma_rat_bound (n : ℕ) (hrank : nrRealPlaces K + 2 * nrComplexPlaces K = n) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ,
      ‖Gammaℝ (1 - L t) ^ nrRealPlaces K * Gammaℂ (1 - L t) ^ nrComplexPlaces K /
        (Gammaℝ (L t) ^ nrRealPlaces K * Gammaℂ (L t) ^ nrComplexPlaces K)‖ ≤
        M * ((1 + |t|) ^ (3 / 4 : ℝ)) ^ n := by
  set r₁ := nrRealPlaces K
  set r₂ := nrComplexPlaces K
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℂ, ∀ t, g t = Gammaℝ (1 - L t) ^ r₁ * Gammaℂ (1 - L t) ^ r₂ /
      (Gammaℝ (L t) ^ r₁ * Gammaℂ (L t) ^ r₂) := ⟨_, fun _ => rfl⟩
  have hL1 : Continuous fun t => 1 - L t := continuous_const.sub L_cont
  have hcont : Continuous g := by
    have hnum : Continuous fun t => Gammaℝ (1 - L t) ^ r₁ * Gammaℂ (1 - L t) ^ r₂ :=
      ((cont_of_inv differentiable_Gammaℝ_inv hL1 GR1_ne).pow _).mul
        ((cont_of_inv differentiable_Gammaℂ_inv hL1 GC1_ne).pow _)
    have hden : Continuous fun t => Gammaℝ (L t) ^ r₁ * Gammaℂ (L t) ^ r₂ :=
      ((cont_of_inv differentiable_Gammaℝ_inv L_cont GR_ne).pow _).mul
        ((cont_of_inv differentiable_Gammaℂ_inv L_cont GC_ne).pow _)
    refine (hnum.div hden fun t => ?_).congr (fun t => (hg t).symm)
    exact mul_ne_zero (pow_ne_zero _ (GR_ne t)) (pow_ne_zero _ (GC_ne t))
  obtain ⟨A₁, T₁, hA₁, hT₁, h₁⟩ := GR_ratio
  obtain ⟨A₂, T₂, hA₂, hT₂, h₂⟩ := GC_ratio
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = max T₁ T₂ := ⟨_, rfl⟩
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont.continuousOn (s := Icc (-T) T))
  have hM₀0 : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0 (by
    have : 1 ≤ T := by rw [hTdef]; exact le_trans hT₁ (le_max_left _ _)
    constructor <;> linarith))
  refine ⟨A₁ ^ r₁ * A₂ ^ r₂ + M₀, by positivity, fun t => ?_⟩
  rw [← hg]
  have hv1 : 1 ≤ (1 + |t|) ^ (3 / 4 : ℝ) := Real.one_le_rpow (by linarith [abs_nonneg t]) (by norm_num)
  have hvn : 1 ≤ ((1 + |t|) ^ (3 / 4 : ℝ)) ^ n := one_le_pow₀ hv1
  by_cases ht : T ≤ |t|
  · have ht1 : T₁ ≤ |t| := le_trans (le_max_left _ _) (hTdef ▸ ht)
    have ht2 : T₂ ≤ |t| := le_trans (le_max_right _ _) (hTdef ▸ ht)
    have e : g t = (Gammaℝ (1 - L t) / Gammaℝ (L t)) ^ r₁ * (Gammaℂ (1 - L t) / Gammaℂ (L t)) ^ r₂ := by
      rw [hg, div_pow, div_pow]; ring
    have hu : |t| ^ (3 / 4 : ℝ) ≤ (1 + |t|) ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow (abs_nonneg t) (by linarith) (by norm_num)
    have hu0 : 0 ≤ |t| ^ (3 / 4 : ℝ) := by positivity
    have a1 := pow_le_pow_left₀ (norm_nonneg _) ((h₁ t ht1).trans (mul_le_mul_of_nonneg_left hu hA₁)) r₁
    have a2 := pow_le_pow_left₀ (norm_nonneg _) ((h₂ t ht2).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0 hu 2) hA₂)) r₂
    rw [mul_pow] at a1 a2
    rw [e, norm_mul, norm_pow, norm_pow]
    calc _ ≤ (A₁ ^ r₁ * ((1 + |t|) ^ (3 / 4 : ℝ)) ^ r₁) * (A₂ ^ r₂ * (((1 + |t|) ^ (3 / 4 : ℝ)) ^ 2) ^ r₂) :=
          mul_le_mul a1 a2 (by positivity) (by positivity)
      _ = A₁ ^ r₁ * A₂ ^ r₂ * ((1 + |t|) ^ (3 / 4 : ℝ)) ^ n := by
          rw [← hrank, pow_add, pow_mul]; ring
      _ ≤ _ := by nlinarith [mul_nonneg hM₀0 (le_trans zero_le_one hvn)]
  · have htI : t ∈ Icc (-T) T := abs_le.mp (le_of_lt (not_le.mp ht))
    have hb := hM₀ t htI
    have hP : 0 ≤ A₁ ^ r₁ * A₂ ^ r₂ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hvn hM₀0, mul_nonneg hP (le_trans zero_le_one hvn)]

end P246iGrowth

open P246iGrowth in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246i_growth (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : Module.finrank ℚ K = n)
    (R : ℂ → ℂ) (hR : Differentiable ℂ R)
    (hRz : ∀ s : ℂ, 1 < s.re → R s = (s - 1) * NumberField.dedekindZeta K s) :
    ∃ C : ℝ, ∀ s : ℂ, (-1 / 4 : ℝ) ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| →
      ‖R s‖ ≤ C * |s.im| ^ ((n : ℝ) + 3 / 4) := by
  have hrank : nrRealPlaces K + 2 * nrComplexPlaces K = n := by
    rw [← hn]; exact card_add_two_mul_card_eq_rank K
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by rw [← hn]; exact Module.finrank_pos)
  -- `R` is the continuation of `p246i_contin`, hence satisfies the functional equation
  obtain ⟨R', hR'd, -, hR'z, hFE, -, -⟩ := LarsenShiftedCarmichael.p246i_contin K
  have hRR : R = R' := by
    refine AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (z₀ := (2 : ℂ))
      (hR.differentiableOn.analyticOnNhd isOpen_univ) (hR'd.differentiableOn.analyticOnNhd isOpen_univ) ?_
    have hU : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by show (1 : ℝ) < (2 : ℂ).re; norm_num)
    filter_upwards [hU] with s hs
    rw [hRz s hs, hR'z s hs]
  subst hRR
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = |(discr K : ℝ)| := ⟨_, rfl⟩
  have hDpos : 0 < D := by rw [hD]; exact abs_pos.mpr (by exact_mod_cast discr_ne_zero K)
  rw [← hD] at hFE
  set α : ℝ := (n : ℝ) + 3 / 4 with hα
  set Z₂ := ∑' m, ‖LSeries.term (fun m => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} : ℂ))
      ((2 : ℝ) : ℂ) m‖ with hZ₂
  set Z₅ := ∑' m, ‖LSeries.term (fun m => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} : ℂ))
      ((5 / 4 : ℝ) : ℂ) m‖ with hZ₅
  have hZ₂0 : 0 ≤ Z₂ := tsum_nonneg fun _ => norm_nonneg _
  have hZ₅0 : 0 ≤ Z₅ := tsum_nonneg fun _ => norm_nonneg _
  obtain ⟨Mγ, hMγ0, hMγ⟩ := gamma_rat_bound K n hrank
  set M : ℝ := Z₂ + 2 * D ^ (3 / 4 : ℝ) * Mγ * Z₅ with hM
  have hM0 : 0 ≤ M := by positivity
  have hpow1 : ∀ t : ℝ, (1 + |t|) ≤ (1 + |t|) ^ α := fun t => by
    have := Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t] : (1 : ℝ) ≤ 1 + |t|)
      (show (1 : ℝ) ≤ α by rw [hα]; linarith)
    rwa [Real.rpow_one] at this
  -- the right edge
  have hright : ∀ z : ℂ, z.re = 2 → ‖R z‖ ≤ M * (1 + |z.im|) ^ α := by
    intro z hz
    rw [hR'z z (by rw [hz]; norm_num), norm_mul]
    have h1 : ‖z - 1‖ ≤ 1 + |z.im| := by
      have := Complex.norm_le_abs_re_add_abs_im (z - 1)
      rw [Complex.sub_re, hz, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at this
      norm_num at this; linarith
    have h2 := norm_zeta_le K (by norm_num : (1 : ℝ) < 2) z hz
    have hp := hpow1 z.im
    have hq : 0 ≤ 2 * D ^ (3 / 4 : ℝ) * Mγ * Z₅ * (1 + |z.im|) ^ α := by positivity
    calc ‖z - 1‖ * ‖dedekindZeta K z‖ ≤ (1 + |z.im|) * Z₂ :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ ≤ (1 + |z.im|) ^ α * Z₂ := mul_le_mul_of_nonneg_right hp hZ₂0
      _ ≤ M * (1 + |z.im|) ^ α := by rw [hM]; nlinarith
  -- the left edge
  have hleft : ∀ z : ℂ, z.re = -1 / 4 → ‖R z‖ ≤ M * (1 + |z.im|) ^ α := by
    intro z hz
    have hzL : z = L z.im := by
      apply Complex.ext <;> simp [L, hz]
    have hz0 : z ≠ 0 := fun h => by rw [h] at hz; norm_num at hz
    have hz1 : z.re < 1 := by rw [hz]; norm_num
    have h1z : 1 < (1 - z).re := by rw [Complex.sub_re, Complex.one_re, hz]; norm_num
    have hζ : R (1 - z) / (-z) = dedekindZeta K (1 - z) := by
      rw [hR'z _ h1z, show 1 - z - 1 = -z by ring, mul_div_cancel_left₀ _ (neg_ne_zero.mpr hz0)]
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr (fun h => by rw [h] at hz; norm_num at hz)
    have hRz' : R z = (z - 1) * ((D : ℂ) ^ ((1 / 2 : ℂ) - z) *
        (Gammaℝ (1 - z) ^ nrRealPlaces K * Gammaℂ (1 - z) ^ nrComplexPlaces K /
          (Gammaℝ z ^ nrRealPlaces K * Gammaℂ z ^ nrComplexPlaces K)) * dedekindZeta K (1 - z)) := by
      rw [← hζ, ← hFE z hz0 hz1]; field_simp
    have hDn : ‖(D : ℂ) ^ ((1 / 2 : ℂ) - z)‖ = D ^ (3 / 4 : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hDpos]; congr 1
      rw [Complex.sub_re, hz]; norm_num
    have hg := hMγ z.im
    rw [← hzL] at hg
    have h1 : ‖z - 1‖ ≤ 2 * (1 + |z.im|) := by
      have := Complex.norm_le_abs_re_add_abs_im (z - 1)
      rw [Complex.sub_re, hz, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at this
      norm_num at this; linarith [abs_nonneg z.im]
    have hζb := norm_zeta_le K (by norm_num : (1 : ℝ) < 5 / 4) (1 - z)
      (by rw [Complex.sub_re, Complex.one_re, hz]; norm_num)
    -- exponents: `(1 + |t|) * ((1 + |t|)^{3/4})^n ≤ (1 + |t|)^α`
    have hexp : (1 + |z.im|) * ((1 + |z.im|) ^ (3 / 4 : ℝ)) ^ n ≤ (1 + |z.im|) ^ α := by
      have hb : (1 : ℝ) ≤ 1 + |z.im| := by linarith [abs_nonneg z.im]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), ← Real.rpow_one_add' (by linarith)
        (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le hb (by rw [hα]; push_cast; linarith)
    rw [hRz', norm_mul, norm_mul, norm_mul, hDn]
    have hq : 0 ≤ (1 + |z.im|) ^ α * Z₂ := by positivity
    calc ‖z - 1‖ * (D ^ (3 / 4 : ℝ) * ‖Gammaℝ (1 - z) ^ nrRealPlaces K * Gammaℂ (1 - z) ^ nrComplexPlaces K /
          (Gammaℝ z ^ nrRealPlaces K * Gammaℂ z ^ nrComplexPlaces K)‖ * ‖dedekindZeta K (1 - z)‖)
        ≤ (2 * (1 + |z.im|)) * (D ^ (3 / 4 : ℝ) * (Mγ * ((1 + |z.im|) ^ (3 / 4 : ℝ)) ^ n) * Z₅) := by
          gcongr
      _ = 2 * D ^ (3 / 4 : ℝ) * Mγ * Z₅ * ((1 + |z.im|) * ((1 + |z.im|) ^ (3 / 4 : ℝ)) ^ n) := by ring
      _ ≤ 2 * D ^ (3 / 4 : ℝ) * Mγ * Z₅ * (1 + |z.im|) ^ α := by gcongr
      _ ≤ M * (1 + |z.im|) ^ α := by rw [hM]; nlinarith
  -- the a priori bound
  obtain ⟨B, C', hBC⟩ := NumberField.exists_norm_sub_one_mul_dedekindZeta_continuation_le_mul_exp_mul_im_sq
    K R hR'd hR'z (-1 / 4) 2
  have hapriori : ∃ c : ℝ, c < Real.pi / (2 - (-1 / 4)) ∧ ∃ B' : ℝ, ∀ z : ℂ, -1 / 4 < z.re → z.re < 2 →
      ‖R z‖ ≤ Real.exp (B' * Real.exp (c * |z.im|)) := by
    refine ⟨1, by rw [lt_div_iff₀ (by norm_num)]; linarith [Real.pi_gt_three], Real.log (max B 1) + 2 * |C'|,
      fun z h1 h2 => ?_⟩
    have hb := hBC z h1.le h2.le
    have hBm : 0 < max B 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hlog0 : 0 ≤ Real.log (max B 1) := Real.log_nonneg (le_max_right _ _)
    have he1 : 1 ≤ Real.exp (1 * |z.im|) := Real.one_le_exp (by positivity)
    have hsq : z.im ^ 2 ≤ 2 * Real.exp (1 * |z.im|) := by
      have := Real.quadratic_le_exp_of_nonneg (abs_nonneg z.im)
      rw [one_mul, ← sq_abs]; nlinarith [abs_nonneg z.im]
    calc ‖R z‖ ≤ B * Real.exp (C' * z.im ^ 2) := hb
      _ ≤ max B 1 * Real.exp (|C'| * z.im ^ 2) := by
          have h0 : 0 ≤ ‖R z‖ := norm_nonneg _
          have hB0 : 0 ≤ B * Real.exp (C' * z.im ^ 2) := h0.trans hb
          have hB' : 0 ≤ B := by
            by_contra hneg; push Not at hneg
            have : B * Real.exp (C' * z.im ^ 2) < 0 := mul_neg_of_neg_of_pos hneg (Real.exp_pos _)
            linarith
          gcongr
          · exact le_max_left _ _
          · exact le_abs_self _
      _ = Real.exp (Real.log (max B 1) + |C'| * z.im ^ 2) := by
          rw [Real.exp_add, Real.exp_log hBm]
      _ ≤ Real.exp ((Real.log (max B 1) + 2 * |C'|) * Real.exp (1 * |z.im|)) := by
          apply Real.exp_le_exp.mpr
          have h3 : |C'| * z.im ^ 2 ≤ |C'| * (2 * Real.exp (1 * |z.im|)) :=
            mul_le_mul_of_nonneg_left hsq (abs_nonneg _)
          nlinarith [mul_le_mul_of_nonneg_left he1 hlog0]
  -- Phragmén–Lindelöf
  obtain ⟨Cpl, hCpl, hPL⟩ := PhragmenLindelof.exists_norm_le_mul_one_add_abs_im_rpow_of_vertical_strip
    (-1 / 4) 2 α (by norm_num) (by rw [hα]; positivity)
  have hall := hPL R M hM0 hR'd.diffContOnCl hapriori hleft hright
  refine ⟨Cpl * M * 2 ^ α, fun s h1 h2 h3 => ?_⟩
  have hs := hall s h1 h2
  have h4 : (1 + |s.im|) ^ α ≤ 2 ^ α * |s.im| ^ α := by
    rw [← Real.mul_rpow (by norm_num) (abs_nonneg _)]
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by rw [hα]; positivity)
  calc ‖R s‖ ≤ Cpl * M * (1 + |s.im|) ^ α := hs
    _ ≤ Cpl * M * (2 ^ α * |s.im| ^ α) := by gcongr
    _ = _ := by ring
