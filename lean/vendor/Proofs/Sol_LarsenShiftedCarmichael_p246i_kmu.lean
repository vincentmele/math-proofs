/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246i_kmu`, Prove2Me theorem 625b98f4-a06e-579d-9982-107d2185baa4
  https://prove2.me/theorems/625b98f4-a06e-579d-9982-107d2185baa4
Submission 5c67a300-958c-4d6d-91ba-41d121dc16b5 by vincentmele,
  submitted 2026-12-30 08:16 UTC, accepted 2026-12-30 08:28 UTC.
Statement by vincentmele, published 2026-12-30 08:07 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 08:28 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246i_kmu`;
  11 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Theorems.Thm_LarsenShiftedCarmichael_p246i_gdecay
import Theorems.Thm_LarsenShiftedCarmichael_p246i_gint

/-!
# Landau's bound for `K(w)` from the oscillatory bound on `Re s = μ = -1/2 - 1/(2n)`

`F(s) = w^{s+n} D^{1/2-s} G(s)` is holomorphic on `-1 < Re s < 0`. Cauchy's theorem on `[μ, -1/4] × [-T, T]`
and the uniform decay `|G(σ ± iT)| ≤ C T^{-1/2}` (`p246i_gdecay`) give
`∫_{-T}^{T} F(μ+it) dt → ∫ F(-1/4+it) dt = 2π K(w)` (the latter integrable by `p246i_gint`).
On `Re s = μ`, `F(μ+it) = w^{μ+n} D^{1/2-μ} e^{it log(w/D)} G(μ+it)`, so every truncation is at most
`w^{μ+n} D^{1/2-μ} A`, and so is the limit. Finally `μ + n = n - 1/2 - 1/(2n)` and `1/2 - μ = 1 + 1/(2n)`.
-/

open Complex MeasureTheory Set Filter Topology NumberField NumberField.InfinitePlace

namespace P246iKmu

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

private lemma alg {a1 a2 w2 wc : ℂ} (h : a1 - a2 + I * w2 - I * wc = 0) : w2 - wc = I * (a1 - a2) := by
  linear_combination (-I) * h + (w2 - wc) * Complex.I_sq

/-- `w^{x+n} ≤ w^{a+n} + w^{b+n}` for `x ∈ [a, b]`. -/
private lemma rpow_le_add {w a b x : ℝ} (hw : 0 < w) (ha : a ≤ x) (hb : x ≤ b) : w ^ x ≤ w ^ a + w ^ b := by
  rcases le_or_gt 1 w with h | h
  · have := Real.rpow_le_rpow_of_exponent_le h hb
    have := Real.rpow_nonneg hw.le a
    linarith
  · have := Real.rpow_le_rpow_of_exponent_ge hw h.le ha
    have := Real.rpow_nonneg hw.le b
    linarith

end P246iKmu

open P246iKmu in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246i_kmu (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : Module.finrank ℚ K = n)
    (hn2 : 2 ≤ n) (A : ℝ)
    (hA : ∀ lam T : ℝ, ‖∫ t in (-T)..T, Complex.exp ((lam : ℂ) * (t : ℂ) * Complex.I) *
        ((Complex.Gammaℝ (1 - (((-1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ nrRealPlaces K *
            Complex.Gammaℂ (1 - (((-1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ nrComplexPlaces K) /
          ((Complex.Gammaℝ (((-1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ nrRealPlaces K *
              Complex.Gammaℂ (((-1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ nrComplexPlaces K) *
            ∏ j ∈ Finset.range (n + 1), ((((-1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) + (j : ℂ))))‖ ≤ A)
    (Kc : ℝ → ℂ)
    (hKc : ∀ w : ℝ, Kc w = ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ,
      (w : ℂ) ^ ((((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) + (n : ℂ)) *
        ((|(discr K : ℝ)| : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
        ((Complex.Gammaℝ (1 - (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ nrRealPlaces K *
            Complex.Gammaℂ (1 - (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ nrComplexPlaces K) /
          ((Complex.Gammaℝ (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ nrRealPlaces K *
              Complex.Gammaℂ (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ nrComplexPlaces K) *
            ∏ j ∈ Finset.range (n + 1), ((((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) + (j : ℂ))))) :
    ∀ w : ℝ, 0 < w → ‖Kc w‖ ≤ A / (2 * Real.pi) * |(discr K : ℝ)| ^ (1 + 1 / (2 * (n : ℝ))) *
      w ^ ((n : ℝ) - 1 / 2 - 1 / (2 * (n : ℝ))) := by
  intro w hw
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = -1 / 2 - 1 / (2 * (n : ℝ)) := ⟨_, rfl⟩
  have hinv : 0 < 1 / (2 * (n : ℝ)) ∧ 1 / (2 * (n : ℝ)) ≤ 1 / 4 := by
    constructor
    · positivity
    · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hμ1 : -1 < μ := by rw [hμ]; linarith [hinv.2]
  have hμc : μ < -1 / 4 := by rw [hμ]; linarith [hinv.1]
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = |(discr K : ℝ)| := ⟨_, rfl⟩
  have hDpos : 0 < D := by rw [hD]; exact abs_pos.mpr (by exact_mod_cast discr_ne_zero K)
  have hw0 : (w : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  have hD0 : (D : ℂ) ≠ 0 := by exact_mod_cast hDpos.ne'
  obtain ⟨F, hF⟩ : ∃ F : ℂ → ℂ, ∀ s, F s = (w : ℂ) ^ (s + (n : ℂ)) * (D : ℂ) ^ ((1 / 2 : ℂ) - s) * G K n s :=
    ⟨_, fun _ => rfl⟩
  -- `Kc w` through `F`
  have hKw : Kc w = ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, F (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * I) := by
    rw [hKc w]; simp only [hF, G, hD]
  -- differentiability of `F` on the strip
  have hFd : ∀ s : ℂ, s.re < 0 → -1 < s.re → DifferentiableAt ℂ F s := by
    intro s h0 h1
    have : F = fun s => (w : ℂ) ^ (s + (n : ℂ)) * (D : ℂ) ^ ((1 / 2 : ℂ) - s) * G K n s := funext hF
    rw [this]
    exact ((DifferentiableAt.const_cpow (f := fun s : ℂ => s + (n : ℂ)) (by fun_prop) (Or.inl hw0)).mul
      (DifferentiableAt.const_cpow (f := fun s : ℂ => (1 / 2 : ℂ) - s) (by fun_prop) (Or.inl hD0))).mul
      (G_diffAt K n h0 h1)
  -- the norm of the cpow factors
  have hnF : ∀ s : ℂ, ‖F s‖ = w ^ (s.re + n) * D ^ ((1 / 2 : ℝ) - s.re) * ‖G K n s‖ := by
    intro s
    rw [hF, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hw,
      Complex.norm_cpow_eq_rpow_re_of_pos hDpos]
    congr 3 <;> simp
  -- integrability on `Re s = -1/4`
  have hint : Integrable (fun t : ℝ => F (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * I)) := by
    have hg := LarsenShiftedCarmichael.p246i_gint K n hn
    have hGi : Integrable (fun t : ℝ => G K n (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * I)) := by
      refine hg.congr (Eventually.of_forall fun t => ?_); simp only [G]
    have hc : Continuous (fun t : ℝ => (w : ℂ) ^ ((((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * I) + (n : ℂ)) *
        (D : ℂ) ^ ((1 / 2 : ℂ) - (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * I))) :=
      ((by fun_prop : Continuous fun t : ℝ => (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * I) + (n : ℂ)).const_cpow
        (Or.inl hw0)).mul ((by fun_prop : Continuous fun t : ℝ =>
          (1 / 2 : ℂ) - (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * I)).const_cpow (Or.inl hD0))
    refine (hGi.bdd_mul (c := w ^ ((-1 / 4 : ℝ) + n) * D ^ ((1 / 2 : ℝ) - (-1 / 4))) hc.aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)).congr (Eventually.of_forall fun t => (hF _).symm)
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hw, Complex.norm_cpow_eq_rpow_re_of_pos hDpos]
    try (apply le_of_eq; congr 2 <;> simp)
  -- the rectangle
  have hrect : ∀ T : ℝ, (∫ t in (-T)..T, F (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * I)) -
      (∫ t in (-T)..T, F ((μ : ℂ) + (t : ℂ) * I)) =
      I * ((∫ x in μ..(-1 / 4 : ℝ), F ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
        ∫ x in μ..(-1 / 4 : ℝ), F ((x : ℂ) + (T : ℂ) * I)) := by
    intro T
    have hd : DifferentiableOn ℂ F (Set.uIcc μ (-1 / 4) ×ℂ Set.uIcc (-T) T) := by
      intro s hs
      have h1 := (Complex.mem_reProdIm.mp hs).1
      rw [Set.uIcc_of_le hμc.le] at h1
      exact (hFd s (by linarith [h1.2]) (by linarith [h1.1])).differentiableWithinAt
    have h := integral_boundary_rect_eq_zero_of_differentiableOn F ⟨μ, -T⟩ ⟨-1 / 4, T⟩ hd
    simp only [smul_eq_mul] at h
    exact alg h
  -- the horizontal sides
  obtain ⟨Cg, hCg⟩ := LarsenShiftedCarmichael.p246i_gdecay K n hn hn2
  obtain ⟨Wc, hWc⟩ : ∃ Wc : ℝ, Wc = (w ^ (μ + n) + w ^ ((-1 / 4 : ℝ) + n)) *
      (D ^ ((1 / 2 : ℝ) - (-1 / 4)) + D ^ ((1 / 2 : ℝ) - μ)) := ⟨_, rfl⟩
  have hhor : ∀ T : ℝ, 1 ≤ T → ∀ τ : ℝ, |τ| = T →
      ‖∫ x in μ..(-1 / 4 : ℝ), F ((x : ℂ) + (τ : ℂ) * I)‖ ≤ Wc * (Cg * T ^ (-(1 / 2 : ℝ))) * (-1 / 4 - μ) := by
    intro T hT τ hτ
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := μ) (b := -1 / 4)
      (C := Wc * (Cg * T ^ (-(1 / 2 : ℝ)))) (f := fun x : ℝ => F ((x : ℂ) + (τ : ℂ) * I)) ?_
    · rwa [abs_of_pos (by linarith : (0 : ℝ) < -1 / 4 - μ)] at this
    intro x hx
    rw [Set.uIoc_of_le hμc.le] at hx
    have hre : ((x : ℂ) + (τ : ℂ) * I).re = x := by simp
    have him : ((x : ℂ) + (τ : ℂ) * I).im = τ := by simp
    have hg := hCg ((x : ℂ) + (τ : ℂ) * I) (by rw [hre, ← hμ]; linarith [hx.1]) (by rw [hre]; linarith [hx.2])
      (by rw [him, hτ]; exact hT)
    rw [him, hτ] at hg
    have hg' : ‖G K n ((x : ℂ) + (τ : ℂ) * I)‖ ≤ Cg * T ^ (-(1 / 2 : ℝ)) := by simpa only [G] using hg
    rw [hnF, hre]
    have h1 : w ^ (x + n) ≤ w ^ (μ + n) + w ^ ((-1 / 4 : ℝ) + n) :=
      rpow_le_add hw (by linarith [hx.1]) (by linarith [hx.2])
    have h2 : D ^ ((1 / 2 : ℝ) - x) ≤ D ^ ((1 / 2 : ℝ) - (-1 / 4)) + D ^ ((1 / 2 : ℝ) - μ) :=
      rpow_le_add hDpos (by linarith [hx.2]) (by linarith [hx.1])
    rw [hWc]
    have hp1 : 0 ≤ w ^ (x + n) := by positivity
    have hp2 : 0 ≤ D ^ ((1 / 2 : ℝ) - x) := by positivity
    calc w ^ (x + n) * D ^ ((1 / 2 : ℝ) - x) * ‖G K n ((x : ℂ) + (τ : ℂ) * I)‖
        ≤ (w ^ (μ + n) + w ^ ((-1 / 4 : ℝ) + n)) * (D ^ ((1 / 2 : ℝ) - (-1 / 4)) + D ^ ((1 / 2 : ℝ) - μ)) *
          (Cg * T ^ (-(1 / 2 : ℝ))) := by
          apply mul_le_mul (mul_le_mul h1 h2 hp2 (by positivity)) hg' (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hHt : Tendsto (fun T : ℝ => (∫ x in μ..(-1 / 4 : ℝ), F ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
      ∫ x in μ..(-1 / 4 : ℝ), F ((x : ℂ) + (T : ℂ) * I)) atTop (𝓝 0) := by
    have hB : Tendsto (fun T : ℝ => 2 * (Wc * (Cg * T ^ (-(1 / 2 : ℝ))) * (-1 / 4 - μ))) atTop (𝓝 0) := by
      have := ((((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul Cg).const_mul Wc).mul_const
        (-1 / 4 - μ)).const_mul 2
      simpa using this
    refine squeeze_zero_norm' ?_ hB
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    calc _ ≤ ‖∫ x in μ..(-1 / 4 : ℝ), F ((x : ℂ) + ((-T : ℝ) : ℂ) * I)‖ +
          ‖∫ x in μ..(-1 / 4 : ℝ), F ((x : ℂ) + (T : ℂ) * I)‖ := norm_sub_le _ _
      _ ≤ _ + _ := add_le_add (hhor T hT (-T) (by rw [abs_neg, abs_of_pos (by linarith)]))
          (hhor T hT T (abs_of_pos (by linarith)))
      _ = _ := by ring
  -- the `μ`-line truncations converge to `2π Kc w`
  have hc_lim := intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
  have hμ_lim : Tendsto (fun T : ℝ => ∫ t in (-T)..T, F ((μ : ℂ) + (t : ℂ) * I)) atTop
      (𝓝 (∫ t : ℝ, F (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * I))) := by
    have := hc_lim.sub (hHt.const_mul I)
    rw [mul_zero, sub_zero] at this
    refine this.congr (fun T => ?_)
    have := hrect T
    simp only [id]
    linear_combination this
  -- each truncation is bounded
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ, C₀ = w ^ (μ + n) * D ^ ((1 / 2 : ℝ) - μ) := ⟨_, rfl⟩
  have hC₀0 : 0 ≤ C₀ := by rw [hC₀]; positivity
  have hpt : ∀ t : ℝ, F ((μ : ℂ) + (t : ℂ) * I) = (C₀ : ℂ) *
      (Complex.exp (((Real.log w - Real.log D : ℝ) : ℂ) * (t : ℂ) * I) * G K n ((μ : ℂ) + (t : ℂ) * I)) := by
    intro t
    rw [hF, hC₀, Complex.ofReal_mul, Complex.ofReal_cpow hw.le, Complex.ofReal_cpow hDpos.le]
    have e1 : (w : ℂ) ^ ((μ : ℂ) + (t : ℂ) * I + (n : ℂ)) =
        (w : ℂ) ^ (((μ + n : ℝ)) : ℂ) * Complex.exp (((Real.log w : ℝ) : ℂ) * ((t : ℂ) * I)) := by
      rw [show (μ : ℂ) + (t : ℂ) * I + (n : ℂ) = ((μ + n : ℝ) : ℂ) + (t : ℂ) * I by push_cast; ring,
        Complex.cpow_add _ _ hw0, Complex.cpow_def_of_ne_zero hw0 ((t : ℂ) * I), Complex.ofReal_log hw.le]
    have e2 : (D : ℂ) ^ ((1 / 2 : ℂ) - ((μ : ℂ) + (t : ℂ) * I)) =
        (D : ℂ) ^ (((1 / 2 - μ : ℝ)) : ℂ) * Complex.exp (((Real.log D : ℝ) : ℂ) * (-((t : ℂ) * I))) := by
      rw [show (1 / 2 : ℂ) - ((μ : ℂ) + (t : ℂ) * I) = ((1 / 2 - μ : ℝ) : ℂ) + -((t : ℂ) * I) by push_cast; ring,
        Complex.cpow_add _ _ hD0, Complex.cpow_def_of_ne_zero hD0 (-((t : ℂ) * I)), Complex.ofReal_log hDpos.le]
    rw [e1, e2]
    have e3 : Complex.exp (((Real.log w : ℝ) : ℂ) * ((t : ℂ) * I)) *
        Complex.exp (((Real.log D : ℝ) : ℂ) * (-((t : ℂ) * I))) =
        Complex.exp (((Real.log w - Real.log D : ℝ) : ℂ) * (t : ℂ) * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [← e3]; ring
  have hbound : ∀ T : ℝ, ‖∫ t in (-T)..T, F ((μ : ℂ) + (t : ℂ) * I)‖ ≤ C₀ * A := by
    intro T
    have h := hA (Real.log w - Real.log D) T
    rw [intervalIntegral.integral_congr (fun t _ => hpt t), intervalIntegral.integral_const_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC₀0]
    refine mul_le_mul_of_nonneg_left ?_ hC₀0
    simpa only [G, hμ] using h
  have hlim := le_of_tendsto' hμ_lim.norm hbound
  -- conclusion
  rw [hKw, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hexp1 : μ + n = (n : ℝ) - 1 / 2 - 1 / (2 * (n : ℝ)) := by rw [hμ]; ring
  have hexp2 : (1 / 2 : ℝ) - μ = 1 + 1 / (2 * (n : ℝ)) := by rw [hμ]; ring
  rw [hC₀, hexp1, hexp2] at hlim
  calc 1 / (2 * Real.pi) * ‖∫ t : ℝ, F (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * I)‖
      ≤ 1 / (2 * Real.pi) * (w ^ ((n : ℝ) - 1 / 2 - 1 / (2 * (n : ℝ))) * D ^ (1 + 1 / (2 * (n : ℝ))) * A) :=
        mul_le_mul_of_nonneg_left hlim (by positivity)
    _ = _ := by rw [hD]; ring
