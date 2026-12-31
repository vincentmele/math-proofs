/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246i_nudecay`, Prove2Me theorem e450a76e-a718-55a3-bf53-99615de32f53
  https://prove2.me/theorems/e450a76e-a718-55a3-bf53-99615de32f53
Submission bd0b8536-6726-44c4-801b-c4a6927f6505 by vincentmele,
  submitted 2026-12-30 08:58 UTC, accepted 2026-12-30 09:00 UTC.
Statement by vincentmele, published 2026-12-30 08:48 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 09:00 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246i_nudecay`;
  42 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Theorems.Thm_Complex_gamma_ratio_fixed_shift_vertical_bound
import Theorems.Thm_Complex_exists_forall_norm_Gamma_le_mul_exp_and_exp_le_mul_norm_Gamma_of_re_mem_Icc_of_one_le_abs_im
import Theorems.Thm_PhragmenLindelof_exists_norm_le_mul_one_add_abs_im_rpow_of_vertical_strip

/-!
# Uniform decay `|G(s)| ≪ |t|^{-3/2}` in the strip `-1/4 ≤ Re s ≤ ν = 1/2 - 1/(2n)`

`G` agrees off `s = 0` with `Gt(s) = γ(1-s) E(s) / ∏_{j=1}^{n} (s+j)` (`E = 1/(s γ(s))` entire), holomorphic on
`-1 < Re s < 1`. For `f(s) = Gt(s) (s - 3)^2`:
* Edges: the vertical-line gamma-ratio bound gives `|G(σ+it)| ≪ |t|^{n(1/2-σ)-n-1} ≤ |t|^{-3/2}` at `σ = -1/4`
  (exponent `-1-n/4`) and `σ = ν` (exponent `-n-1/2`), so `|f| ≪ (1+|t|)^{1/2}`.
* A priori: the two-sided vertical-strip bound for `Γ` gives polynomial growth of `f`.
Phragmén–Lindelöf (`α = 1/2`) gives `|f| ≪ (1+|t|)^{1/2}`, hence `|G(s)| ≤ |f(s)|/t² ≪ |t|^{-3/2}` for `|t| ≥ 1`.
-/

open Complex MeasureTheory Set Filter Topology NumberField NumberField.InfinitePlace

namespace P246iNudecay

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


/-- Its holomorphic version across `s = 0`. -/
private noncomputable def Gt (K : Type) [Field K] [NumberField K] (n : ℕ) (s : ℂ) : ℂ :=
  (Gammaℝ (1 - s) ^ nrRealPlaces K * Gammaℂ (1 - s) ^ nrComplexPlaces K) *
    E (nrRealPlaces K) (nrComplexPlaces K) s * (∏ j ∈ Finset.range n, (s + ((j : ℂ) + 1)))⁻¹

private lemma prodP_ne (n : ℕ) {s : ℂ} (h : -1 < s.re) : ∏ j ∈ Finset.range n, (s + ((j : ℂ) + 1)) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]; intro j _ hj
  have := congrArg Complex.re hj; simp at this
  have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  linarith

private lemma Gt_eq (K : Type) [Field K] [NumberField K] (n : ℕ) {s : ℂ} (hs : s ≠ 0) (h : -1 < s.re) :
    Gt K n s = G K n s := by
  have hr : 1 ≤ nrRealPlaces K + nrComplexPlaces K := by
    have := card_add_two_mul_card_eq_rank K
    have h1 : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
    omega
  have hE := s_E (nrRealPlaces K) (nrComplexPlaces K) hr s hs
  have hEs : E (nrRealPlaces K) (nrComplexPlaces K) s =
      (Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K)⁻¹ / s := by
    rw [← hE]; field_simp
  have hprod : ∏ j ∈ Finset.range (n + 1), (s + (j : ℂ)) = s * ∏ j ∈ Finset.range n, (s + ((j : ℂ) + 1)) := by
    rw [Finset.prod_range_succ', mul_comm]; push_cast; simp only [add_zero]
  unfold Gt G
  rw [hEs, hprod, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]
  ring

private lemma Gt_diffAt (K : Type) [Field K] [NumberField K] (n : ℕ) {s : ℂ} (h0 : s.re < 1) (h1 : -1 < s.re) :
    DifferentiableAt ℂ (Gt K n) s := by
  have h1s : 0 < (1 - s).re := by simp; linarith
  have hnum : DifferentiableAt ℂ (fun s : ℂ => Gammaℝ (1 - s) ^ nrRealPlaces K *
      Gammaℂ (1 - s) ^ nrComplexPlaces K) s :=
    ((gdiff differentiable_Gammaℝ_inv (f := fun s => 1 - s) (by fun_prop)
        (Gammaℝ_ne_zero_of_re_pos h1s)).pow _).mul
      ((gdiff differentiable_Gammaℂ_inv (f := fun s => 1 - s) (by fun_prop) (GC_ne_pos h1s)).pow _)
  have hP : DifferentiableAt ℂ (fun s : ℂ => (∏ j ∈ Finset.range n, (s + ((j : ℂ) + 1)))⁻¹) s :=
    (DifferentiableAt.inv (by fun_prop) (prodP_ne n h1))
  exact (hnum.mul ((diff_E _ _) s)).mul hP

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


/-- `x^{-3/2} (1+x)^2 ≤ 4 (1+x)^{1/2}` for `x ≥ 1`. -/
private lemma sqrt_aux2 {x : ℝ} (hx : 1 ≤ x) : x ^ (-(3 / 2 : ℝ)) * (1 + x) ^ 2 ≤ 4 * (1 + x) ^ (1 / 2 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have h1x : 0 < 1 + x := by linarith
  have hsq : (1 + x) ^ 2 = (1 + x) ^ (1 / 2 : ℝ) * (1 + x) ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_add h1x, ← Real.rpow_natCast]; norm_num
  have hq : x ^ (-(3 / 2 : ℝ)) * (1 + x) ^ (3 / 2 : ℝ) = ((1 + x) / x) ^ (3 / 2 : ℝ) := by
    rw [Real.div_rpow h1x.le hx0.le, Real.rpow_neg hx0.le, div_eq_mul_inv]; ring
  have h2 : ((1 + x) / x) ^ (3 / 2 : ℝ) ≤ 4 := by
    calc ((1 + x) / x) ^ (3 / 2 : ℝ) ≤ 2 ^ (3 / 2 : ℝ) := by
          apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
          rw [div_le_iff₀ hx0]; linarith
      _ ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 4 := by norm_num
  calc x ^ (-(3 / 2 : ℝ)) * (1 + x) ^ 2 = (x ^ (-(3 / 2 : ℝ)) * (1 + x) ^ (3 / 2 : ℝ)) * (1 + x) ^ (1 / 2 : ℝ) := by
        rw [hsq]; ring
    _ ≤ 4 * (1 + x) ^ (1 / 2 : ℝ) := by
        rw [hq]; exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg h1x.le _)

set_option maxHeartbeats 1000000 in
/-- Edge bound on `Re s = σ` (`σ ≠ 0`, `-1 < σ < 1`, exponent `≤ -3/2`) for `Gt(s) (s - 3)^2`. -/
private lemma edge (K : Type) [Field K] [NumberField K] (n : ℕ) (hrank : nrRealPlaces K + 2 * nrComplexPlaces K = n)
    {σ : ℝ} (hσ0 : σ < 1) (hσ1 : -1 < σ) (hσne : σ ≠ 0) (he : (n : ℝ) * (1 / 2 - σ) - (n + 1) ≤ -3 / 2) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, ‖Gt K n ((σ : ℂ) + (t : ℂ) * I) * (((σ : ℂ) + (t : ℂ) * I) - 3) ^ 2‖ ≤
      M * (1 + |t|) ^ (1 / 2 : ℝ) := by
  have hL : Continuous fun t : ℝ => (σ : ℂ) + (t : ℂ) * I := by fun_prop
  have hre : ∀ t : ℝ, ((σ : ℂ) + (t : ℂ) * I).re = σ := fun t => by simp
  have him : ∀ t : ℝ, ((σ : ℂ) + (t : ℂ) * I).im = t := fun t => by simp
  have hcont : Continuous fun t : ℝ => Gt K n ((σ : ℂ) + (t : ℂ) * I) * (((σ : ℂ) + (t : ℂ) * I) - 3) ^ 2 := by
    refine Continuous.mul (continuous_iff_continuousAt.2 fun t => ?_) ((hL.sub continuous_const).pow 2)
    exact (Gt_diffAt K n (by rw [hre]; exact hσ0) (by rw [hre]; exact hσ1)).continuousAt.comp hL.continuousAt
  obtain ⟨A₁, T₁, hA₁, hT₁, h₁⟩ := GR_line σ
  obtain ⟨A₂, T₂, hA₂, hT₂, h₂⟩ := GC_line σ
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = max T₁ T₂ := ⟨_, rfl⟩
  have hT1 : 1 ≤ T := by rw [hTdef]; exact le_trans hT₁ (le_max_left _ _)
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont.continuousOn (s := Icc (-T) T))
  have hM₀0 : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0 (by constructor <;> linarith))
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = A₁ ^ nrRealPlaces K * A₂ ^ nrComplexPlaces K := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hBdef]; exact mul_nonneg (pow_nonneg hA₁ _) (pow_nonneg hA₂ _)
  refine ⟨64 * B + M₀, by linarith, fun t => ?_⟩
  have hv1 : 1 ≤ (1 + |t|) ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith [abs_nonneg t]) (by norm_num)
  by_cases ht : T ≤ |t|
  · have ht1 : T₁ ≤ |t| := le_trans (le_max_left _ _) (hTdef ▸ ht)
    have ht2 : T₂ ≤ |t| := le_trans (le_max_right _ _) (hTdef ▸ ht)
    have htpos : 0 < |t| := by linarith
    have htg1 : 1 ≤ |t| := by linarith
    set s : ℂ := (σ : ℂ) + (t : ℂ) * I with hs
    have hs0 : s ≠ 0 := fun h => by have := congrArg Complex.re h; rw [hre] at this; simp at this; exact hσne this
    obtain ⟨u, hudef⟩ : ∃ u : ℝ, u = |t| ^ (1 / 2 - σ) := ⟨_, rfl⟩
    have hu0 : 0 ≤ u := by rw [hudef]; exact Real.rpow_nonneg (abs_nonneg t) _
    have a1 := pow_le_pow_left₀ (norm_nonneg _) (h₁ s (hre t) (by rw [him]; exact ht1)) (nrRealPlaces K)
    have a2 := pow_le_pow_left₀ (norm_nonneg _) (h₂ s (hre t) (by rw [him]; exact ht2)) (nrComplexPlaces K)
    rw [him, ← hudef, mul_pow] at a1 a2
    have hnum : ‖(Gammaℝ (1 - s) / Gammaℝ s) ^ nrRealPlaces K * (Gammaℂ (1 - s) / Gammaℂ s) ^ nrComplexPlaces K‖ ≤
        B * u ^ n := by
      rw [norm_mul, norm_pow, norm_pow, hBdef, ← hrank, pow_add, pow_mul]
      calc _ ≤ (A₁ ^ nrRealPlaces K * u ^ nrRealPlaces K) * (A₂ ^ nrComplexPlaces K * (u ^ 2) ^ nrComplexPlaces K) :=
            mul_le_mul a1 a2 (pow_nonneg (norm_nonneg _) _)
              (mul_nonneg (pow_nonneg hA₁ _) (pow_nonneg hu0 _))
        _ = _ := by ring
    have hden := norm_prod_ge n s
    rw [him] at hden
    have hG : ‖G K n s‖ ≤ B * |t| ^ (-(3 / 2 : ℝ)) := by
      rw [G_split, norm_div]
      have hexp : u ^ n / |t| ^ (n + 1) ≤ |t| ^ (-(3 / 2 : ℝ)) := by
        rw [hudef, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg t), ← Real.rpow_natCast,
          ← Real.rpow_sub htpos]
        apply Real.rpow_le_rpow_of_exponent_le htg1
        push_cast; linarith
      have hP : 0 < ‖∏ j ∈ Finset.range (n + 1), (s + (j : ℂ))‖ :=
        lt_of_lt_of_le (pow_pos htpos _) hden
      calc _ ≤ B * u ^ n / ‖∏ j ∈ Finset.range (n + 1), (s + (j : ℂ))‖ :=
            div_le_div_of_nonneg_right hnum hP.le
        _ ≤ B * u ^ n / |t| ^ (n + 1) :=
            div_le_div_of_nonneg_left (mul_nonneg hB0 (pow_nonneg hu0 _)) (pow_pos htpos _) hden
        _ = B * (u ^ n / |t| ^ (n + 1)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hexp hB0
    have hs3 : ‖s - 3‖ ≤ 4 * (1 + |t|) := by
      have := Complex.norm_le_abs_re_add_abs_im (s - 3)
      rw [Complex.sub_re, hre, Complex.sub_im, him] at this
      have h3 : |σ - (3 : ℂ).re| ≤ 4 := by
        rw [show (3 : ℂ).re = 3 by norm_num, abs_le]; constructor <;> linarith
      have h4 : |t - (3 : ℂ).im| = |t| := by rw [show (3 : ℂ).im = 0 by norm_num, sub_zero]
      rw [h4] at this; linarith [abs_nonneg t]
    have hs3' : ‖(s - 3) ^ 2‖ ≤ 16 * (1 + |t|) ^ 2 := by
      rw [norm_pow]
      calc ‖s - 3‖ ^ 2 ≤ (4 * (1 + |t|)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hs3 2
        _ = _ := by ring
    have hsq := sqrt_aux2 htg1
    rw [norm_mul, Gt_eq K n hs0 (by rw [hre]; exact hσ1)]
    calc ‖G K n s‖ * ‖(s - 3) ^ 2‖ ≤ (B * |t| ^ (-(3 / 2 : ℝ))) * (16 * (1 + |t|) ^ 2) :=
          mul_le_mul hG hs3' (norm_nonneg _) (mul_nonneg hB0 (Real.rpow_nonneg (abs_nonneg t) _))
      _ = 16 * B * (|t| ^ (-(3 / 2 : ℝ)) * (1 + |t|) ^ 2) := by ring
      _ ≤ 16 * B * (4 * (1 + |t|) ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hsq (by linarith)
      _ ≤ (64 * B + M₀) * (1 + |t|) ^ (1 / 2 : ℝ) := by
          have hX : (0 : ℝ) ≤ (1 + |t|) ^ (1 / 2 : ℝ) := le_trans zero_le_one hv1
          have := mul_nonneg hM₀0 hX
          linarith
  · have htI : t ∈ Icc (-T) T := abs_le.mp (le_of_lt (not_le.mp ht))
    have hb := hM₀ t htI
    have h1 := mul_le_mul_of_nonneg_left hv1 hM₀0
    have h2 := mul_nonneg (by linarith : (0 : ℝ) ≤ 64 * B) (le_trans zero_le_one hv1)
    linarith

/-- A priori polynomial growth of `Gt(s) (s - 3)^2` in the strip `a < Re s < b`, `-1 < a`, `b ≤ 1/2`. -/
private lemma apriori (K : Type) [Field K] [NumberField K] (n : ℕ) {a b : ℝ} (ha : -1 < a) (hb : b ≤ 1 / 2) :
    ∃ B : ℝ, ∀ z : ℂ, a < z.re → z.re < b →
      ‖Gt K n z * (z - 3) ^ 2‖ ≤ Real.exp (B * Real.exp (1 * |z.im|)) := by
  obtain ⟨A, N, hAN⟩ :=
    Complex.exists_forall_norm_Gamma_le_mul_exp_and_exp_le_mul_norm_Gamma_of_re_mem_Icc_of_one_le_abs_im (-1) 2
  have hcomp : IsCompact (Set.Icc a b ×ℂ Set.Icc (-2 : ℝ) 2) := isCompact_Icc.reProdIm isCompact_Icc
  have hcont : ContinuousOn (fun z => Gt K n z * (z - 3) ^ 2) (Set.Icc a b ×ℂ Set.Icc (-2 : ℝ) 2) := by
    intro z hz
    have h1 := (Complex.mem_reProdIm.mp hz).1
    exact ((Gt_diffAt K n (by linarith [h1.2]) (by linarith [h1.1])).continuousAt.mul
      ((continuousAt_id.sub continuousAt_const).pow 2)).continuousWithinAt
  obtain ⟨M₁, hM₁⟩ := hcomp.exists_bound_of_continuousOn hcont
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 16 * (A ^ 2) ^ (nrRealPlaces K + nrComplexPlaces K) := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = 2 * N * (nrRealPlaces K + nrComplexPlaces K) + 2 := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; exact mul_nonneg (by norm_num) (pow_nonneg (sq_nonneg A) _)
  have hbig : ∀ z : ℂ, a < z.re → z.re < b → 2 ≤ |z.im| → ‖Gt K n z * (z - 3) ^ 2‖ ≤ Q * (1 + |z.im|) ^ k := by
    intro z h1 h2 h3
    set y := |z.im| with hy
    have hy0 : 0 ≤ y := abs_nonneg _
    have hx0 : z.re < 1 / 2 := by linarith
    have hx1 : -1 < z.re := by linarith
    have hz0 : z ≠ 0 := fun h => by rw [h] at hy; simp at hy; linarith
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
    have hGb : ‖G K n z‖ ≤ (A ^ 2) ^ (nrRealPlaces K + nrComplexPlaces K) *
        (1 + y) ^ (2 * N * (nrRealPlaces K + nrComplexPlaces K)) := by
      rw [G_split, norm_div, norm_mul, norm_pow, norm_pow]
      have a1 := pow_le_pow_left₀ (norm_nonneg _) hR (nrRealPlaces K)
      have a2 := pow_le_pow_left₀ (norm_nonneg _) hC (nrComplexPlaces K)
      have hnum : ‖Gammaℝ (1 - z) / Gammaℝ z‖ ^ nrRealPlaces K * ‖Gammaℂ (1 - z) / Gammaℂ z‖ ^ nrComplexPlaces K ≤
          (A ^ 2) ^ (nrRealPlaces K + nrComplexPlaces K) *
            (1 + y) ^ (2 * N * (nrRealPlaces K + nrComplexPlaces K)) := by
        calc _ ≤ (A ^ 2 * (1 + y) ^ (2 * N)) ^ nrRealPlaces K * (A ^ 2 * (1 + y) ^ (2 * N)) ^ nrComplexPlaces K :=
              mul_le_mul a1 a2 (pow_nonneg (norm_nonneg _) _)
                (pow_nonneg (mul_nonneg (sq_nonneg A) (pow_nonneg (by linarith) _)) _)
          _ = _ := by rw [← pow_add, mul_pow]; ring
      exact (div_le_self (mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _))
        hden).trans hnum
    have hs3' : ‖(z - 3) ^ 2‖ ≤ 16 * (1 + y) ^ 2 := by
      rw [norm_pow]
      calc ‖z - 3‖ ^ 2 ≤ (4 * (1 + y)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hs3 2
        _ = _ := by ring
    rw [norm_mul, Gt_eq K n hz0 (by linarith), hk, pow_add, hQ]
    calc ‖G K n z‖ * ‖(z - 3) ^ 2‖ ≤ ((A ^ 2) ^ (nrRealPlaces K + nrComplexPlaces K) *
          (1 + y) ^ (2 * N * (nrRealPlaces K + nrComplexPlaces K))) * (16 * (1 + y) ^ 2) :=
          mul_le_mul hGb hs3' (norm_nonneg _)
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
  have hQf : 0 ≤ Q * k.factorial * Real.exp 1 :=
    mul_nonneg (mul_nonneg hQ0 (Nat.cast_nonneg _)) (Real.exp_pos 1).le
  have hbound : ‖Gt K n z * (z - 3) ^ 2‖ ≤ (|M₁| + Q * k.factorial * Real.exp 1) * Real.exp y := by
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

end P246iNudecay

open P246iNudecay in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246i_nudecay (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : Module.finrank ℚ K = n)
    (hn2 : 2 ≤ n) :
    ∃ C : ℝ, ∀ s : ℂ, (-1 / 4 : ℝ) ≤ s.re → s.re ≤ 1 / 2 - 1 / (2 * (n : ℝ)) → 1 ≤ |s.im| →
      ‖(Complex.Gammaℝ (1 - s) ^ nrRealPlaces K * Complex.Gammaℂ (1 - s) ^ nrComplexPlaces K) /
          ((Complex.Gammaℝ s ^ nrRealPlaces K * Complex.Gammaℂ s ^ nrComplexPlaces K) *
            ∏ j ∈ Finset.range (n + 1), (s + (j : ℂ)))‖ ≤ C * |s.im| ^ (-(3 / 2 : ℝ)) := by
  have hrank : nrRealPlaces K + 2 * nrComplexPlaces K = n := by
    rw [← hn]; exact card_add_two_mul_card_eq_rank K
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν = 1 / 2 - 1 / (2 * (n : ℝ)) := ⟨_, rfl⟩
  have hinv : 0 < 1 / (2 * (n : ℝ)) ∧ 1 / (2 * (n : ℝ)) ≤ 1 / 4 := by
    constructor
    · positivity
    · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hν0 : 0 < ν := by rw [hν]; linarith [hinv.2]
  have hν1 : ν < 1 / 2 := by rw [hν]; linarith [hinv.1]
  have heν : (n : ℝ) * (1 / 2 - ν) - (n + 1) ≤ -3 / 2 := by
    have : (n : ℝ) * (1 / 2 - ν) = 1 / 2 := by rw [hν]; field_simp; ring
    linarith
  have hec : (n : ℝ) * (1 / 2 - (-1 / 4)) - (n + 1) ≤ -3 / 2 := by linarith
  obtain ⟨M₁, hM₁0, hM₁⟩ := edge K n hrank (σ := -1 / 4) (by norm_num) (by norm_num) (by norm_num) hec
  obtain ⟨M₂, hM₂0, hM₂⟩ := edge K n hrank (σ := ν) (by linarith) (by linarith) hν0.ne' heν
  obtain ⟨Bap, hBap⟩ := apriori K n (a := -1 / 4) (b := ν) (by norm_num) hν1.le
  obtain ⟨Cpl, hCpl, hPL⟩ :=
    PhragmenLindelof.exists_norm_le_mul_one_add_abs_im_rpow_of_vertical_strip (-1 / 4) ν (1 / 2) (by linarith)
      (by norm_num)
  have hM0 : 0 ≤ M₁ + M₂ := by linarith
  have hDC : DiffContOnCl ℂ (fun z => Gt K n z * (z - 3) ^ 2) (Complex.re ⁻¹' Set.Ioo (-1 / 4) ν) := by
    apply DifferentiableOn.diffContOnCl
    rw [Complex.closure_preimage_re, closure_Ioo (by linarith : (-1 / 4 : ℝ) ≠ ν)]
    intro z hz
    exact ((Gt_diffAt K n (by linarith [hz.2]) (by linarith [hz.1])).mul
      ((differentiableAt_id.sub (differentiableAt_const _)).pow 2)).differentiableWithinAt
  have hc1 : (1 : ℝ) < Real.pi / (ν - (-1 / 4)) := by
    rw [lt_div_iff₀ (by linarith)]; linarith [Real.pi_gt_three]
  have hedge : ∀ σ : ℝ, ∀ M : ℝ, (∀ t : ℝ, ‖Gt K n ((σ : ℂ) + (t : ℂ) * I) * (((σ : ℂ) + (t : ℂ) * I) - 3) ^ 2‖ ≤
      M * (1 + |t|) ^ (1 / 2 : ℝ)) → ∀ z : ℂ, z.re = σ →
      ‖Gt K n z * (z - 3) ^ 2‖ ≤ M * (1 + |z.im|) ^ (1 / 2 : ℝ) := by
    intro σ M h z hz
    have hzL : z = (σ : ℂ) + (z.im : ℂ) * I := by apply Complex.ext <;> simp [hz]
    have := h z.im
    rw [← hzL] at this
    exact this
  have hl := hedge (-1 / 4) (M₁ + M₂) (fun t => (hM₁ t).trans (mul_le_mul_of_nonneg_right (by linarith)
    (Real.rpow_nonneg (by linarith [abs_nonneg t]) _)))
  have hr := hedge ν (M₁ + M₂) (fun t => (hM₂ t).trans (mul_le_mul_of_nonneg_right (by linarith)
    (Real.rpow_nonneg (by linarith [abs_nonneg t]) _)))
  have hall := hPL (fun z => Gt K n z * (z - 3) ^ 2) (M₁ + M₂) hM0 hDC ⟨1, hc1, Bap, hBap⟩
    (by simpa using hl) hr
  refine ⟨2 * Cpl * (M₁ + M₂), fun s h1 h2 h3 => ?_⟩
  show ‖G K n s‖ ≤ _
  have hf := hall s h1 (by rw [hν]; exact h2)
  have htpos : 0 < |s.im| := by linarith
  have hs0 : s ≠ 0 := fun h => by rw [h] at h3; simp at h3; linarith
  rw [norm_mul, Gt_eq K n hs0 (by linarith)] at hf
  have hs3 : |s.im| ^ 2 ≤ ‖(s - 3) ^ 2‖ := by
    rw [norm_pow]
    have := abs_im_le_norm (s - 3)
    rw [Complex.sub_im, show (3 : ℂ).im = 0 by norm_num, sub_zero] at this
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have hG : ‖G K n s‖ * |s.im| ^ 2 ≤ Cpl * (M₁ + M₂) * (1 + |s.im|) ^ (1 / 2 : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left hs3 (norm_nonneg _)) hf
  have hsq := (sqrt_aux h3).2
  have hpow : |s.im| ^ (1 / 2 : ℝ) = |s.im| ^ (-(3 / 2 : ℝ)) * |s.im| ^ 2 := by
    rw [show |s.im| ^ 2 = |s.im| ^ ((2 : ℕ) : ℝ) by rw [Real.rpow_natCast], ← Real.rpow_add htpos]; norm_num
  have hCM : 0 ≤ Cpl * (M₁ + M₂) := mul_nonneg hCpl.le hM0
  rw [← mul_le_mul_iff_of_pos_right (pow_pos htpos 2)]
  calc ‖G K n s‖ * |s.im| ^ 2 ≤ Cpl * (M₁ + M₂) * (1 + |s.im|) ^ (1 / 2 : ℝ) := hG
    _ ≤ Cpl * (M₁ + M₂) * (2 * |s.im| ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hsq hCM
    _ = 2 * Cpl * (M₁ + M₂) * |s.im| ^ (-(3 / 2 : ℝ)) * |s.im| ^ 2 := by rw [hpow]; ring
