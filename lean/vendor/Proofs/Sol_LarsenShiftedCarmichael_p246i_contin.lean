/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246i_contin`, Prove2Me theorem c5aba2f6-f063-5589-8921-7db96b10742e
  https://prove2.me/theorems/c5aba2f6-f063-5589-8921-7db96b10742e
Submission d3e913d9-2e66-43ab-8757-c9bc9564752e by vincentmele,
  submitted 2026-12-30 06:57 UTC, accepted 2026-12-30 06:59 UTC.
Statement by vincentmele, published 2026-12-30 06:57 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 06:59 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246i_contin`;
  19 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Theorems.Thm_NumberField_exists_completedDedekindZeta_package

/-!
# The continuation of `(s - 1) ζ_K(s)`, its value at `1`, the functional equation, and `ζ_K(0)`

From Hecke's continuation (`NumberField.exists_completedDedekindZeta_package`: `Λ(s) = D^{s/2} γ(s) ζ_K(s)` on
`Re s > 1`, `Λ(1 - s) = Λ(s)`, `ξ(s) = s(s-1)Λ(s)` entire), with `γ = Γ_ℝ^{r₁} Γ_ℂ^{r₂}`:
* `E(s) = 1/(s γ(s))` is entire: `1/(s Γ_ℝ(s)) = π^{s/2}/(2Γ(s/2 + 1))`, `1/(s Γ_ℂ(s)) = (2π)^s/(2Γ(s + 1))`;
* `R(s) = D^{-s/2} ξ(s) E(s)` is entire and equals `(s - 1) ζ_K(s)` on `Re s > 1`;
* `R(1) = κ` (Mathlib's residue as `s → 1⁺`), `R(s)/(s-1) = D^{1/2 - s} γ(1-s)/γ(s) · R(1-s)/(-s)`;
* `R(0) = ξ(0) E(0) = ξ(1) E(0)`, `ξ(1) = κ D^{1/2} π^{-r₂}`, `E(0) ∈ {0, 1/2}`, so `|R(0)| ≤ √D κ`.
-/

open Complex NumberField Filter Topology

namespace P246iContin

/-- `1/Γ_ℝ`, entire. -/
private noncomputable def invR (s : ℂ) : ℂ := (Real.pi : ℂ) ^ (s / 2) * (Gamma (s / 2))⁻¹
/-- `1/Γ_ℂ`, entire. -/
private noncomputable def invC (s : ℂ) : ℂ := (2 * Real.pi : ℂ) ^ s / 2 * (Gamma s)⁻¹
/-- `1/(s Γ_ℝ(s))`, entire. -/
private noncomputable def eR (s : ℂ) : ℂ := (Real.pi : ℂ) ^ (s / 2) / 2 * (Gamma (s / 2 + 1))⁻¹
/-- `1/(s Γ_ℂ(s))`, entire. -/
private noncomputable def eC (s : ℂ) : ℂ := (2 * Real.pi : ℂ) ^ s / 2 * (Gamma (s + 1))⁻¹

private lemma hπ0 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
private lemma h2π0 : (2 * Real.pi : ℂ) ≠ 0 := by
  have : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
  rw [this]; exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)

private lemma invR_eq (s : ℂ) : invR s = (Gammaℝ s)⁻¹ := by
  rw [invR, Gammaℝ, mul_inv, show -s / 2 = -(s / 2) by ring, Complex.cpow_neg, inv_inv]

private lemma invC_eq (s : ℂ) : invC s = (Gammaℂ s)⁻¹ := by
  rw [invC, Gammaℂ_def, mul_inv, mul_inv, Complex.cpow_neg, inv_inv]; ring

private lemma s_eR (s : ℂ) (hs : s ≠ 0) : s * eR s = invR s := by
  rw [eR, invR]
  have hs2 : s / 2 ≠ 0 := div_ne_zero hs two_ne_zero
  rw [Complex.Gamma_add_one _ hs2]
  by_cases hg : Gamma (s / 2) = 0
  · simp [hg]
  · field_simp

private lemma s_eC (s : ℂ) (hs : s ≠ 0) : s * eC s = invC s := by
  rw [eC, invC, Complex.Gamma_add_one _ hs]
  by_cases hg : Gamma s = 0
  · simp [hg]
  · field_simp

private lemma diff_invGamma_comp (f : ℂ → ℂ) (hf : Differentiable ℂ f) : Differentiable ℂ fun s => (Gamma (f s))⁻¹ :=
  Complex.differentiable_one_div_Gamma.comp hf

private lemma diff_invR : Differentiable ℂ invR := by
  unfold invR
  exact ((differentiable_id.div_const 2).const_cpow (Or.inl hπ0)).mul
    (diff_invGamma_comp _ (differentiable_id.div_const 2))

private lemma diff_invC : Differentiable ℂ invC := by
  unfold invC
  exact ((differentiable_id.const_cpow (Or.inl h2π0)).div_const 2).mul
    (diff_invGamma_comp _ differentiable_id)

private lemma diff_eR : Differentiable ℂ eR := by
  unfold eR
  exact (((differentiable_id.div_const 2).const_cpow (Or.inl hπ0)).div_const 2).mul
    (diff_invGamma_comp _ ((differentiable_id.div_const 2).add_const 1))

private lemma diff_eC : Differentiable ℂ eC := by
  unfold eC
  exact ((differentiable_id.const_cpow (Or.inl h2π0)).div_const 2).mul
    (diff_invGamma_comp _ (differentiable_id.add_const 1))

/-- `E(s) = 1/(s γ(s))`, entire; a case split on whether there is a real place. -/
private noncomputable def E (r₁ r₂ : ℕ) (s : ℂ) : ℂ :=
  if 1 ≤ r₁ then eR s * invR s ^ (r₁ - 1) * invC s ^ r₂ else eC s * invC s ^ (r₂ - 1)

private lemma diff_E (r₁ r₂ : ℕ) : Differentiable ℂ (E r₁ r₂) := by
  unfold E
  split_ifs
  · exact (diff_eR.mul (diff_invR.pow _)).mul (diff_invC.pow _)
  · exact diff_eC.mul (diff_invC.pow _)

private lemma s_E (r₁ r₂ : ℕ) (h : 1 ≤ r₁ + r₂) (s : ℂ) (hs : s ≠ 0) :
    s * E r₁ r₂ s = (Gammaℝ s ^ r₁ * Gammaℂ s ^ r₂)⁻¹ := by
  unfold E
  rw [mul_inv, ← inv_pow, ← inv_pow, ← invR_eq, ← invC_eq]
  split_ifs with h1
  · obtain ⟨a, rfl⟩ : ∃ a, r₁ = a + 1 := ⟨r₁ - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ, ← s_eR s hs]; ring
  · have : r₁ = 0 := by omega
    subst this
    obtain ⟨b, rfl⟩ : ∃ b, r₂ = b + 1 := ⟨r₂ - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ, ← s_eC s hs]; ring

private lemma E_zero (r₁ r₂ : ℕ) : (E r₁ r₂ 0).im = 0 ∧ ‖E r₁ r₂ 0‖ ≤ 1 / 2 := by
  have hR : invR 0 = 0 := by simp [invR, Complex.Gamma_zero]
  have hC : invC 0 = 0 := by simp [invC, Complex.Gamma_zero]
  have heR : eR 0 = 1 / 2 := by simp [eR, Complex.Gamma_one]
  have heC : eC 0 = 1 / 2 := by simp [eC, Complex.Gamma_one]
  have hpow : ∀ k : ℕ, ((0 : ℂ) ^ k).im = 0 ∧ ‖(0 : ℂ) ^ k‖ ≤ 1 := by
    intro k; rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp
    · rw [zero_pow h.ne']; simp
  unfold E
  split_ifs
  · rw [heR, hR, hC]
    obtain ⟨h1, h2⟩ := hpow (r₁ - 1); obtain ⟨h3, h4⟩ := hpow r₂
    refine ⟨by simp [Complex.mul_im, h1, h3], ?_⟩
    rw [norm_mul, norm_mul]
    have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [this]
    calc 1 / 2 * ‖(0 : ℂ) ^ (r₁ - 1)‖ * ‖(0 : ℂ) ^ r₂‖ ≤ 1 / 2 * 1 * 1 := by gcongr
      _ = 1 / 2 := by ring
  · rw [heC, hC]
    obtain ⟨h1, h2⟩ := hpow (r₂ - 1)
    refine ⟨by simp [Complex.mul_im, h1], ?_⟩
    rw [norm_mul]
    have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [this]
    calc 1 / 2 * ‖(0 : ℂ) ^ (r₂ - 1)‖ ≤ 1 / 2 * 1 := by gcongr
      _ = 1 / 2 := by ring

end P246iContin

open P246iContin in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246i_contin (K : Type) [Field K] [NumberField K] :
    ∃ R : ℂ → ℂ, Differentiable ℂ R ∧ R 1 = (dedekindZeta_residue K : ℂ) ∧
      (∀ s : ℂ, 1 < s.re → R s = (s - 1) * dedekindZeta K s) ∧
      (∀ s : ℂ, s ≠ 0 → s.re < 1 →
        R s / (s - 1) = (((|(discr K : ℝ)| : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - s)) *
          (Gammaℝ (1 - s) ^ InfinitePlace.nrRealPlaces K * Gammaℂ (1 - s) ^ InfinitePlace.nrComplexPlaces K /
            (Gammaℝ s ^ InfinitePlace.nrRealPlaces K * Gammaℂ s ^ InfinitePlace.nrComplexPlaces K)) *
          (R (1 - s) / (-s))) ∧
      ‖R 0‖ ≤ Real.sqrt |(discr K : ℝ)| * dedekindZeta_residue K ∧ (R 0).im = 0 := by
  obtain ⟨Λ, hΛd, hFE, hΛζ, ⟨ξ, hξd, hξΛ, -⟩, -, -⟩ := NumberField.exists_completedDedekindZeta_package K
  set r₁ := InfinitePlace.nrRealPlaces K with hr₁
  set r₂ := InfinitePlace.nrComplexPlaces K with hr₂
  have hrk : r₁ + 2 * r₂ = Module.finrank ℚ K := InfinitePlace.card_add_two_mul_card_eq_rank K
  have hfin : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hr : 1 ≤ r₁ + r₂ := by omega
  set D : ℝ := |(discr K : ℝ)| with hDdef
  have hD0 : 0 < D := by
    rw [hDdef, abs_pos]; exact_mod_cast NumberField.discr_ne_zero K
  have hDc : (((|NumberField.discr K| : ℤ) : ℂ)) = ((D : ℝ) : ℂ) := by
    rw [hDdef, ← Int.cast_abs, Complex.ofReal_intCast]
  have hDc0 : ((D : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hD0.ne'
  set γ : ℂ → ℂ := fun s => Gammaℝ s ^ r₁ * Gammaℂ s ^ r₂ with hγ
  have hγe : ∀ s, γ s = Gammaℝ s ^ r₁ * Gammaℂ s ^ r₂ := fun s => rfl
  have hγ0 : ∀ s : ℂ, 0 < s.re → γ s ≠ 0 := fun s hs => by
    have hC : Gammaℂ s ≠ 0 := by
      rw [Gammaℂ_def]
      exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl h2π0)))
        (Complex.Gamma_ne_zero_of_re_pos hs)
    exact mul_ne_zero (pow_ne_zero _ (Gammaℝ_ne_zero_of_re_pos hs)) (pow_ne_zero _ hC)
  set R : ℂ → ℂ := fun s => ((D : ℝ) : ℂ) ^ (-s / 2) * ξ s * E r₁ r₂ s with hRdef
  have hRd : Differentiable ℂ R :=
    ((differentiable_id.neg.div_const 2).const_cpow (Or.inl hDc0)).mul hξd |>.mul (diff_E r₁ r₂)
  -- R / (s - 1) = D^{-s/2} Λ(s)/γ(s) off {0, 1}
  have hRΛ : ∀ s : ℂ, s ≠ 0 → s ≠ 1 → R s / (s - 1) = ((D : ℝ) : ℂ) ^ (-s / 2) * Λ s * (γ s)⁻¹ := by
    intro s hs0 hs1
    have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    rw [hRdef]; simp only
    rw [hξΛ s hs0 hs1, ← s_E r₁ r₂ hr s hs0]
    field_simp
  -- R = (s - 1) ζ_K on Re s > 1
  have hRζ : ∀ s : ℂ, 1 < s.re → R s = (s - 1) * dedekindZeta K s := by
    intro s hs
    have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
    have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
    have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have hγs := hγ0 s (by linarith)
    have hc : ((D : ℝ) : ℂ) ^ (-s / 2) * ((D : ℝ) : ℂ) ^ (s / 2) = 1 := by
      rw [← Complex.cpow_add _ _ hDc0]; ring_nf; simp
    have h2 : R s / (s - 1) = dedekindZeta K s := by
      rw [hRΛ s hs0 hs1, hΛζ s hs, hDc]
      calc ((D : ℝ) : ℂ) ^ (-s / 2) * (((D : ℝ) : ℂ) ^ (s / 2) * Gammaℝ s ^ r₁ * Gammaℂ s ^ r₂ *
              dedekindZeta K s) * (γ s)⁻¹
          = (((D : ℝ) : ℂ) ^ (-s / 2) * ((D : ℝ) : ℂ) ^ (s / 2)) * (γ s * (γ s)⁻¹) * dedekindZeta K s := by
            rw [hγe]; ring
        _ = dedekindZeta K s := by rw [hc, mul_inv_cancel₀ hγs]; ring
    rw [div_eq_iff hs1'] at h2
    rw [h2]; ring
  -- R(1) = κ
  have hR1 : R 1 = (dedekindZeta_residue K : ℂ) := by
    have hlim := NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K
    have hcont : Tendsto (fun s : ℝ => R (s : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (R 1)) := by
      have : Tendsto (fun s : ℝ => R (s : ℂ)) (𝓝 (1 : ℝ)) (𝓝 (R ((1 : ℝ) : ℂ))) :=
        (hRd.continuous.comp Complex.continuous_ofReal).tendsto 1
      simpa using this.mono_left nhdsWithin_le_nhds
    have heq : (fun s : ℝ => R (s : ℂ)) =ᶠ[𝓝[>] (1 : ℝ)] fun s : ℝ => ((s : ℂ) - 1) * dedekindZeta K s := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact hRζ s (by simpa using hs)
    exact tendsto_nhds_unique (hcont.congr' heq) hlim
  -- ξ(0) = ξ(1)
  have hξsym : ∀ s : ℂ, s ≠ 0 → s ≠ 1 → ξ (1 - s) = ξ s := by
    intro s hs0 hs1
    have h1s0 : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
    have h1s1 : 1 - s ≠ 1 := by intro h; apply hs0; linear_combination -h
    rw [hξΛ (1 - s) h1s0 h1s1, hξΛ s hs0 hs1, hFE s hs0 hs1]
    ring
  have hξ01 : ξ 0 = ξ 1 := by
    have h1 : Tendsto (fun s => ξ (1 - s)) (𝓝[≠] (0 : ℂ)) (𝓝 (ξ 1)) := by
      have : Tendsto (fun s => ξ (1 - s)) (𝓝 (0 : ℂ)) (𝓝 (ξ (1 - 0))) :=
        (hξd.continuous.comp (continuous_const.sub continuous_id)).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto ξ (𝓝[≠] (0 : ℂ)) (𝓝 (ξ 0)) := hξd.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have heq : (fun s => ξ (1 - s)) =ᶠ[𝓝[≠] (0 : ℂ)] ξ := by
      have hne1 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ≠ 1 := by
        have : ∀ᶠ s in 𝓝 (0 : ℂ), s ≠ 1 := isOpen_ne.mem_nhds (by norm_num)
        exact this.filter_mono nhdsWithin_le_nhds
      filter_upwards [self_mem_nhdsWithin, hne1] with s hs0 hs1
      exact hξsym s hs0 hs1
    exact tendsto_nhds_unique (h1.congr' heq) h2 |>.symm
  -- E(1) = π^{r₂}, ξ(1) = κ D^{1/2} π^{-r₂}
  have hE1 : E r₁ r₂ 1 = (γ 1)⁻¹ := by
    have := s_E r₁ r₂ hr 1 one_ne_zero
    rw [one_mul] at this; exact this
  have hγ1 : γ 1 = (1 / (Real.pi : ℂ)) ^ r₂ := by
    rw [hγe, Gammaℝ_one, Gammaℂ_one, one_pow, one_mul]
  have hξ1 : ξ 1 * E r₁ r₂ 1 = (dedekindZeta_residue K : ℂ) * ((D : ℝ) : ℂ) ^ (1 / 2 : ℂ) := by
    have h : ((D : ℝ) : ℂ) ^ (-(1 : ℂ) / 2) * ξ 1 * E r₁ r₂ 1 = (dedekindZeta_residue K : ℂ) := hR1
    have hc : ((D : ℝ) : ℂ) ^ (1 / 2 : ℂ) * ((D : ℝ) : ℂ) ^ (-(1 : ℂ) / 2) = 1 := by
      rw [← Complex.cpow_add _ _ hDc0]; norm_num
    calc ξ 1 * E r₁ r₂ 1 = (((D : ℝ) : ℂ) ^ (1 / 2 : ℂ) * ((D : ℝ) : ℂ) ^ (-(1 : ℂ) / 2)) * (ξ 1 * E r₁ r₂ 1) := by
          rw [hc]; ring
      _ = ((D : ℝ) : ℂ) ^ (1 / 2 : ℂ) * (((D : ℝ) : ℂ) ^ (-(1 : ℂ) / 2) * ξ 1 * E r₁ r₂ 1) := by ring
      _ = (dedekindZeta_residue K : ℂ) * ((D : ℝ) : ℂ) ^ (1 / 2 : ℂ) := by rw [h]; ring
  refine ⟨R, hRd, hR1, hRζ, ?_, ?_⟩
  · -- the functional equation
    intro s hs0 hsre
    have hs1 : s ≠ 1 := by intro h; rw [h] at hsre; simp at hsre
    have h1s0 : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
    have h1s1 : 1 - s ≠ 1 := by intro h; apply hs0; linear_combination -h
    have hγ1s : γ (1 - s) ≠ 0 := hγ0 _ (by simp; linarith)
    rw [hRΛ s hs0 hs1]
    have h2 : R (1 - s) / (-s) = ((D : ℝ) : ℂ) ^ (-(1 - s) / 2) * Λ (1 - s) * (γ (1 - s))⁻¹ := by
      have := hRΛ (1 - s) h1s0 h1s1
      rw [show (1 - s) - 1 = -s by ring] at this
      exact this
    rw [h2, hFE s hs0 hs1, ← hγe (1 - s), ← hγe s, div_eq_mul_inv (γ (1 - s))]
    have hc : ((D : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - s) * ((D : ℝ) : ℂ) ^ (-(1 - s) / 2) = ((D : ℝ) : ℂ) ^ (-s / 2) := by
      rw [← Complex.cpow_add _ _ hDc0]; ring_nf
    calc ((D : ℝ) : ℂ) ^ (-s / 2) * Λ s * (γ s)⁻¹
        = (((D : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - s) * ((D : ℝ) : ℂ) ^ (-(1 - s) / 2)) * Λ s *
            (γ (1 - s) * (γ (1 - s))⁻¹) * (γ s)⁻¹ := by rw [hc, mul_inv_cancel₀ hγ1s]; ring
      _ = _ := by ring
  · -- R(0)
    have hR0 : R 0 = (dedekindZeta_residue K : ℂ) * ((D : ℝ) : ℂ) ^ (1 / 2 : ℂ) * (Real.pi : ℂ) ^ (-(r₂ : ℂ)) *
        E r₁ r₂ 0 := by
      simp only [hRdef, neg_zero, zero_div, Complex.cpow_zero, one_mul]
      rw [hξ01]
      have hE1' : E r₁ r₂ 1 = (Real.pi : ℂ) ^ r₂ := by
        rw [hE1, hγ1, one_div, inv_pow, inv_inv]
      have hξ1' : ξ 1 = (dedekindZeta_residue K : ℂ) * ((D : ℝ) : ℂ) ^ (1 / 2 : ℂ) * (Real.pi : ℂ) ^ (-(r₂ : ℂ)) := by
        have hπr : (Real.pi : ℂ) ^ r₂ ≠ 0 := pow_ne_zero _ hπ0
        rw [hE1'] at hξ1
        rw [Complex.cpow_neg, Complex.cpow_natCast]
        field_simp
        linear_combination hξ1
      rw [hξ1']
    obtain ⟨hEim, hEn⟩ := E_zero r₁ r₂
    have hsq : ((D : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt D : ℝ) : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hD0.le]; push_cast; ring_nf
    have hπr : (Real.pi : ℂ) ^ (-(r₂ : ℂ)) = (((Real.pi ^ r₂)⁻¹ : ℝ) : ℂ) := by
      rw [Complex.cpow_neg, Complex.cpow_natCast]; push_cast; rfl
    rw [hR0, hsq, hπr]
    have hκ : 0 ≤ dedekindZeta_residue K := (dedekindZeta_residue_pos K).le
    have hπ1 : ((Real.pi : ℝ) ^ r₂)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [Real.pi_gt_three]))
    have hπ0' : 0 ≤ ((Real.pi : ℝ) ^ r₂)⁻¹ := by positivity
    refine ⟨?_, ?_⟩
    · rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hκ,
        abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hπ0']
      have hs0 : 0 ≤ Real.sqrt D := Real.sqrt_nonneg _
      calc dedekindZeta_residue K * Real.sqrt D * ((Real.pi : ℝ) ^ r₂)⁻¹ * ‖E r₁ r₂ 0‖
          ≤ dedekindZeta_residue K * Real.sqrt D * 1 * 1 := by gcongr; linarith
        _ = Real.sqrt D * dedekindZeta_residue K := by ring
    · rw [show (dedekindZeta_residue K : ℂ) * ((Real.sqrt D : ℝ) : ℂ) * (((Real.pi ^ r₂)⁻¹ : ℝ) : ℂ) =
          ((dedekindZeta_residue K * Real.sqrt D * (Real.pi ^ r₂)⁻¹ : ℝ) : ℂ) by push_cast; ring,
        Complex.im_ofReal_mul, hEim, mul_zero]
