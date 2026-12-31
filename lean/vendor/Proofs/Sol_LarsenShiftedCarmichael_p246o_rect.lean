/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246o_rect`, Prove2Me theorem 83e4be26-9264-57fc-8d5d-b23406e4ce0a
  https://prove2.me/theorems/83e4be26-9264-57fc-8d5d-b23406e4ce0a
Submission 7f3d2e53-19fc-4123-af4f-24331c874658 by vincentmele,
  submitted 2026-12-30 04:47 UTC, accepted 2026-12-30 04:48 UTC.
Statement by vincentmele, published 2026-12-30 04:45 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 04:48 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246o_rect`;
  5 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib

/-!
# Shifting the Perron contour for `x^s / (s (s+1) ζ(s))`

On a rectangle `[σ₁, κ] × [-T, T]` with `0 < σ₁ < 1 < κ` on which `ζ` has no zero except possibly the
pole `s = 1`, the function `x^s / (s (s+1)) · Z(s)`, where `Z = 1/ζ` off `1` and `Z(1) = 0`, is continuous
(`1/ζ(s) → 0` at the pole, by `riemannZeta_residue_one`) and holomorphic off `{1}`; Cauchy's theorem for a
rectangle (Mathlib's `integral_boundary_rect_eq_zero_of_differentiable_on_off_countable`) gives the identity.
On the boundary the function is `x^s / (s (s+1) ζ(s))`, because the boundary misses `s = 1`.
-/

open Complex Set Filter Topology

namespace P246oRect

/-- `1/ζ`, with the removable value `0` at the pole. -/
private noncomputable def Z (s : ℂ) : ℂ := if s = 1 then 0 else (riemannZeta s)⁻¹

private lemma inv_zeta_tendsto_one : Tendsto (fun s => (riemannZeta s)⁻¹) (𝓝[≠] (1 : ℂ)) (𝓝 0) := by
  have h := riemannZeta_residue_one
  have h2 : Tendsto (fun s : ℂ => s - 1) (𝓝[≠] (1 : ℂ)) (𝓝 0) := by
    have : Tendsto (fun s : ℂ => s - 1) (𝓝 (1 : ℂ)) (𝓝 (1 - 1)) :=
      (continuous_id.sub continuous_const).tendsto 1
    rw [sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h3 := h2.mul (h.inv₀ one_ne_zero)
  rw [zero_mul] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  show (s - 1) * ((s - 1) * riemannZeta s)⁻¹ = (riemannZeta s)⁻¹
  rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hs1, one_mul]

private lemma Z_continuousAt_one : ContinuousAt Z 1 := by
  rw [continuousAt_iff_punctured_nhds]
  have : Z 1 = 0 := by simp [Z]
  rw [this]
  refine inv_zeta_tendsto_one.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : s ≠ 1 := hs
  simp [Z, hs']

private lemma Z_eventuallyEq {s : ℂ} (hs : s ≠ 1) : Z =ᶠ[𝓝 s] fun z => (riemannZeta z)⁻¹ := by
  filter_upwards [isOpen_compl_singleton.mem_nhds hs] with z hz
  simp [Z, Set.mem_compl_singleton_iff.mp hz]

private lemma Z_differentiableAt {s : ℂ} (hs : s ≠ 1) (hζ : riemannZeta s ≠ 0) : DifferentiableAt ℂ Z s :=
  ((differentiableAt_riemannZeta hs).inv hζ).congr_of_eventuallyEq (Z_eventuallyEq hs)

end P246oRect

open P246oRect in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246o_rect (x σ₁ κ T : ℝ) (hx : 0 < x) (hσ₁ : 0 < σ₁) (hσ₁1 : σ₁ < 1) (hκ : 1 < κ)
    (hT : 0 < T)
    (hzf : ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ κ → |s.im| ≤ T → s ≠ 1 → riemannZeta s ≠ 0) :
    Complex.I * (∫ t in (-T)..T, (x : ℂ) ^ ((κ : ℂ) + t * Complex.I) /
        (((κ : ℂ) + t * Complex.I) * ((κ : ℂ) + t * Complex.I + 1) *
          riemannZeta ((κ : ℂ) + t * Complex.I))) -
      Complex.I * (∫ t in (-T)..T, (x : ℂ) ^ ((σ₁ : ℂ) + t * Complex.I) /
        (((σ₁ : ℂ) + t * Complex.I) * ((σ₁ : ℂ) + t * Complex.I + 1) *
          riemannZeta ((σ₁ : ℂ) + t * Complex.I))) =
    (∫ u in σ₁..κ, (x : ℂ) ^ ((u : ℂ) + T * Complex.I) /
        (((u : ℂ) + T * Complex.I) * ((u : ℂ) + T * Complex.I + 1) *
          riemannZeta ((u : ℂ) + T * Complex.I))) -
      ∫ u in σ₁..κ, (x : ℂ) ^ ((u : ℂ) - T * Complex.I) /
        (((u : ℂ) - T * Complex.I) * ((u : ℂ) - T * Complex.I + 1) *
          riemannZeta ((u : ℂ) - T * Complex.I)) := by
  set G : ℂ → ℂ := fun s => (x : ℂ) ^ s / (s * (s + 1) * riemannZeta s) with hG
  set f : ℂ → ℂ := fun s => (x : ℂ) ^ s / (s * (s + 1)) * Z s with hf
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hfG : ∀ s, s ≠ 1 → f s = G s := by
    intro s hs
    simp only [hf, hG, Z, if_neg hs]
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv (s * (s + 1))]
    ring
  have hss : ∀ s : ℂ, 0 < s.re → s * (s + 1) ≠ 0 := by
    intro s hs h
    rcases mul_eq_zero.mp h with h | h
    · rw [h] at hs; simp at hs
    · have := congrArg Complex.re h; simp at this; linarith
  have hA : ∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ (fun s : ℂ => (x : ℂ) ^ s / (s * (s + 1))) s := by
    intro s hs
    exact (differentiableAt_id.const_cpow (Or.inl hx0)).div
      (differentiableAt_id.mul (differentiableAt_id.add_const 1)) (hss s hs)
  have hmem : ∀ s ∈ Set.uIcc σ₁ κ ×ℂ Set.uIcc (-T) T, σ₁ ≤ s.re ∧ s.re ≤ κ ∧ |s.im| ≤ T := by
    intro s hs
    rw [Complex.mem_reProdIm, Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)] at hs
    exact ⟨hs.1.1, hs.1.2, abs_le.mpr hs.2⟩
  have Hc : ContinuousOn f (Set.uIcc σ₁ κ ×ℂ Set.uIcc (-T) T) := by
    intro s hs
    obtain ⟨h1, h2, h3⟩ := hmem s hs
    have hre : 0 < s.re := by linarith
    by_cases h : s = 1
    · subst h
      exact ((hA 1 (by simp)).continuousAt.mul Z_continuousAt_one).continuousWithinAt
    · exact ((hA s hre).mul (Z_differentiableAt h (hzf s h1 h2 h3 h))).continuousAt.continuousWithinAt
  have Hd : ∀ s ∈ Ioo (min σ₁ κ) (max σ₁ κ) ×ℂ Ioo (min (-T) T) (max (-T) T) \ {1},
      DifferentiableAt ℂ f s := by
    intro s hs
    have hs1 : s ≠ 1 := hs.2
    have hs' : s ∈ Set.uIcc σ₁ κ ×ℂ Set.uIcc (-T) T := by
      have := hs.1
      rw [Complex.mem_reProdIm] at this ⊢
      exact ⟨Set.Ioo_subset_Icc_self this.1, Set.Ioo_subset_Icc_self this.2⟩
    obtain ⟨h1, h2, h3⟩ := hmem s hs'
    exact (hA s (by linarith)).mul (Z_differentiableAt hs1 (hzf s h1 h2 h3 hs1))
  have key := integral_boundary_rect_eq_zero_of_differentiable_on_off_countable f
    ⟨σ₁, -T⟩ ⟨κ, T⟩ {1} (countable_singleton 1) Hc Hd
  simp only at key
  -- identify the four sides
  have e1 : (∫ u in σ₁..κ, f ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) =
      ∫ u in σ₁..κ, G ((u : ℂ) - T * I) := by
    refine intervalIntegral.integral_congr fun u _ => ?_
    have : (u : ℂ) + ((-T : ℝ) : ℂ) * I = (u : ℂ) - T * I := by push_cast; ring
    simp only [this]
    apply hfG
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have e2 : (∫ u in σ₁..κ, f ((u : ℂ) + (T : ℂ) * I)) = ∫ u in σ₁..κ, G ((u : ℂ) + T * I) := by
    refine intervalIntegral.integral_congr fun u _ => ?_
    apply hfG
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have e3 : (∫ t in (-T)..T, f ((κ : ℂ) + t * I)) = ∫ t in (-T)..T, G ((κ : ℂ) + t * I) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    apply hfG
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have e4 : (∫ t in (-T)..T, f ((σ₁ : ℂ) + t * I)) = ∫ t in (-T)..T, G ((σ₁ : ℂ) + t * I) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    apply hfG
    intro h; have := congrArg Complex.re h; simp at this; linarith
  rw [e1, e2, e3, e4, smul_eq_mul, smul_eq_mul] at key
  simp only [hG] at key
  linear_combination key
