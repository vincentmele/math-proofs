/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246i_nushift`, Prove2Me theorem 327e535d-b581-593e-aa01-3e0ae3af787f
  https://prove2.me/theorems/327e535d-b581-593e-aa01-3e0ae3af787f
Submission 04e10993-98dd-4b7e-b5da-500f47a21bcc by vincentmele,
  submitted 2026-12-30 08:52 UTC, accepted 2026-12-30 09:00 UTC.
Statement by vincentmele, published 2026-12-30 08:34 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 09:00 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246i_nushift`;
  29 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Theorems.Thm_LarsenShiftedCarmichael_p246i_nudecay

/-!
# The `n`-th difference of Landau's kernel as an integral on `Re s = ν = 1/2 - 1/(2n)`

`Ξ(s) = ∑ (-1)^{n-l} C(n,l) (w+lz)^{s+n}`. By linearity, `∑ (-1)^{n-l} C(n,l) K(w+lz) = (1/2π) ∫ Ξ D^{1/2-s} G` on
`Re s = -1/4`. The kernel `G` agrees off `s = 0` with `Gt(s) = γ(1-s) E(s) / ∏_{j=1}^{n} (s+j)`, `E = 1/(s γ(s))` entire,
which is holomorphic on `-1 < Re s < 1`. Cauchy's theorem on `[-1/4, ν] × [-T, T]` for `Ξ D^{1/2-s} Gt`, the uniform
decay `|G(σ ± iT)| ≤ C T^{-3/2}` (`p246i_nudecay`) on the horizontal sides, and integrability on both lines (the same
decay, plus continuity) give the identity, with no residue at `s = 0`.
-/

open Complex MeasureTheory Set Filter Topology NumberField NumberField.InfinitePlace

namespace P246iNushift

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


/-- The kernel of the statement. -/
private noncomputable def G (K : Type) [Field K] [NumberField K] (n : ℕ) (s : ℂ) : ℂ :=
  (Gammaℝ (1 - s) ^ nrRealPlaces K * Gammaℂ (1 - s) ^ nrComplexPlaces K) /
    ((Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K) * ∏ j ∈ Finset.range (n + 1), (s + (j : ℂ)))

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

private lemma GC_ne_pos {s : ℂ} (h : 0 < s.re) : Gammaℂ s ≠ 0 := by
  rw [Gammaℂ_def]
  have h2 : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_pos.ne')
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl h2)))
    (Complex.Gamma_ne_zero_of_re_pos h)

private lemma gdiff {Γf : ℂ → ℂ} (hd : Differentiable ℂ (fun s => (Γf s)⁻¹)) {f : ℂ → ℂ} {s : ℂ}
    (hf : DifferentiableAt ℂ f s) (hne : Γf (f s) ≠ 0) : DifferentiableAt ℂ (fun s => Γf (f s)) s := by
  have := ((hd (f s)).comp s hf).inv (inv_ne_zero hne)
  exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by simp)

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

private lemma alg {a1 a2 w2 wc : ℂ} (h : a1 - a2 + I * w2 - I * wc = 0) : w2 - wc = I * (a1 - a2) := by
  linear_combination (-I) * h + (w2 - wc) * Complex.I_sq

private lemma rpow_le_add {w a b x : ℝ} (hw : 0 < w) (ha : a ≤ x) (hb : x ≤ b) : w ^ x ≤ w ^ a + w ^ b := by
  rcases le_or_gt 1 w with h | h
  · have := Real.rpow_le_rpow_of_exponent_le h hb
    have := Real.rpow_nonneg hw.le a
    linarith
  · have := Real.rpow_le_rpow_of_exponent_ge hw h.le ha
    have := Real.rpow_nonneg hw.le b
    linarith

private lemma phi_eq (r a u : ℝ) (ha : 0 ≤ a) (hu : 0 ≤ u) : a ^ r * (1 + u) ^ (-r) = (a / (1 + u)) ^ r := by
  rw [Real.rpow_neg (by linarith), Real.div_rpow ha (by linarith), div_eq_mul_inv]

/-- A continuous function with `|g t| ≤ B |t|^{-r}` for `|t| ≥ 1`, `r > 1`, is integrable. -/
private lemma integrable_of_bound {g : ℝ → ℂ} (hg : Continuous g) {B r : ℝ} (hB : 0 ≤ B) (hr : 1 < r)
    (hb : ∀ t : ℝ, 1 ≤ |t| → ‖g t‖ ≤ B * |t| ^ (-r)) : Integrable g := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg.continuousOn (s := Icc (-1 : ℝ) 1))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by norm_num))
  have hr0 : 0 ≤ r := by linarith
  have hint : Integrable (fun t : ℝ => (B + M) * (2 / (1 + |t|)) ^ r) := by
    have := (integrable_one_add_norm (E := ℝ) (μ := volume) (r := r) (by simp; linarith)).const_mul
      ((B + M) * 2 ^ r)
    refine this.congr (Eventually.of_forall fun t => ?_)
    simp only [Real.norm_eq_abs]
    rw [mul_assoc, phi_eq _ _ _ (by norm_num) (abs_nonneg t)]
  refine hint.mono' hg.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  have h1pos : 0 < 1 + |t| := by positivity
  have hΦ0 : 0 ≤ (2 / (1 + |t|)) ^ r := Real.rpow_nonneg (by positivity) _
  by_cases ht : 1 ≤ |t|
  · have hbt := hb t ht
    have htr : |t| ^ (-r) ≤ (2 / (1 + |t|)) ^ r := by
      rw [Real.rpow_neg (abs_nonneg t), ← Real.inv_rpow (abs_nonneg t)]
      apply Real.rpow_le_rpow (inv_nonneg.2 (abs_nonneg t)) _ hr0
      rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) h1pos]
      linarith
    have := mul_le_mul_of_nonneg_left htr hB
    have := mul_nonneg hM0 hΦ0
    nlinarith
  · have htI : t ∈ Icc (-1 : ℝ) 1 := abs_le.mp (le_of_lt (not_le.mp ht))
    have hbt := hM t htI
    have hΦ1 : 1 ≤ (2 / (1 + |t|)) ^ r := by
      apply Real.one_le_rpow _ hr0
      rw [one_le_div h1pos]; linarith [not_le.mp ht]
    have := mul_le_mul_of_nonneg_left hΦ1 hM0
    have := mul_nonneg hB hΦ0
    nlinarith

end P246iNushift

open P246iNushift in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246i_nushift (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : Module.finrank ℚ K = n)
    (hn2 : 2 ≤ n)
    (Kc : ℝ → ℂ)
    (hKc : ∀ w : ℝ, Kc w = ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ,
      (w : ℂ) ^ ((((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) + (n : ℂ)) *
        ((|(discr K : ℝ)| : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
        ((Complex.Gammaℝ (1 - (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ nrRealPlaces K *
            Complex.Gammaℂ (1 - (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ nrComplexPlaces K) /
          ((Complex.Gammaℝ (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ nrRealPlaces K *
              Complex.Gammaℂ (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ nrComplexPlaces K) *
            ∏ j ∈ Finset.range (n + 1), ((((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) + (j : ℂ)))))
    (w z : ℝ) (hw : 0 < w) (hz : 0 < z) :
    MeasureTheory.Integrable (fun t : ℝ =>
      (∑ l ∈ Finset.range (n + 1), (((-1 : ℝ) ^ (n - l) * (n.choose l : ℝ) : ℝ) : ℂ) *
          (((w + (l : ℝ) * z : ℝ)) : ℂ) ^ ((((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) + (n : ℂ))) *
        ((|(discr K : ℝ)| : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
        ((Complex.Gammaℝ (1 - (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ nrRealPlaces K *
            Complex.Gammaℂ (1 - (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ nrComplexPlaces K) /
          ((Complex.Gammaℝ (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ nrRealPlaces K *
              Complex.Gammaℂ (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ nrComplexPlaces K) *
            ∏ j ∈ Finset.range (n + 1), ((((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) + (j : ℂ))))) ∧
    ∑ l ∈ Finset.range (n + 1), (((-1 : ℝ) ^ (n - l) * (n.choose l : ℝ) : ℝ) : ℂ) * Kc (w + (l : ℝ) * z) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ,
      (∑ l ∈ Finset.range (n + 1), (((-1 : ℝ) ^ (n - l) * (n.choose l : ℝ) : ℝ) : ℂ) *
          (((w + (l : ℝ) * z : ℝ)) : ℂ) ^ ((((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) + (n : ℂ))) *
        ((|(discr K : ℝ)| : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
        ((Complex.Gammaℝ (1 - (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ nrRealPlaces K *
            Complex.Gammaℂ (1 - (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ nrComplexPlaces K) /
          ((Complex.Gammaℝ (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ nrRealPlaces K *
              Complex.Gammaℂ (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ nrComplexPlaces K) *
            ∏ j ∈ Finset.range (n + 1), ((((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) + (j : ℂ)))) := by
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν = 1 / 2 - 1 / (2 * (n : ℝ)) := ⟨_, rfl⟩
  have hinv : 0 < 1 / (2 * (n : ℝ)) ∧ 1 / (2 * (n : ℝ)) ≤ 1 / 4 := by
    constructor
    · positivity
    · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hν0 : 0 < ν := by rw [hν]; linarith [hinv.2]
  have hν1 : ν < 1 / 2 := by rw [hν]; linarith [hinv.1]
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = |(discr K : ℝ)| := ⟨_, rfl⟩
  have hDpos : 0 < D := by rw [hD]; exact abs_pos.mpr (by exact_mod_cast discr_ne_zero K)
  have hD0 : (D : ℂ) ≠ 0 := by exact_mod_cast hDpos.ne'
  obtain ⟨Cd, hCd⟩ := LarsenShiftedCarmichael.p246i_nudecay K n hn hn2
  have hCd' : ∀ s : ℂ, -1 / 4 ≤ s.re → s.re ≤ ν → 1 ≤ |s.im| → ‖G K n s‖ ≤ Cd * |s.im| ^ (-(3 / 2 : ℝ)) :=
    fun s h1 h2 h3 => by have := hCd s h1 (by rw [← hν]; exact h2) h3; simpa only [G] using this
  have hCd0 : 0 ≤ Cd := by
    have := hCd' ((-1 / 4 : ℝ) + I) (by simp) (by simp; linarith) (by simp)
    have h1 : |((((-1 / 4 : ℝ) : ℂ) + I)).im| = 1 := by simp
    rw [h1, Real.one_rpow, mul_one] at this
    exact (norm_nonneg _).trans this
  -- the coefficients and the functions
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℂ, ∀ l, c l = (((-1 : ℝ) ^ (n - l) * (n.choose l : ℝ) : ℝ) : ℂ) := ⟨_, fun _ => rfl⟩
  obtain ⟨Fl, hFl⟩ : ∃ Fl : ℕ → ℂ → ℂ, ∀ l s, Fl l s =
      (((w + (l : ℝ) * z : ℝ)) : ℂ) ^ (s + (n : ℂ)) * (D : ℂ) ^ ((1 / 2 : ℂ) - s) * Gt K n s := ⟨_, fun _ _ => rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℂ → ℂ, ∀ s, F s = ∑ l ∈ Finset.range (n + 1), c l * Fl l s := ⟨_, fun _ => rfl⟩
  have hwl : ∀ l : ℕ, 0 < w + (l : ℝ) * z := fun l => by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) l) hz.le; linarith
  have hFld : ∀ l s, s.re < 1 → -1 < s.re → DifferentiableAt ℂ (Fl l) s := by
    intro l s h0 h1
    have : Fl l = fun s => (((w + (l : ℝ) * z : ℝ)) : ℂ) ^ (s + (n : ℂ)) * (D : ℂ) ^ ((1 / 2 : ℂ) - s) * Gt K n s :=
      funext (hFl l)
    rw [this]
    exact ((DifferentiableAt.const_cpow (f := fun s : ℂ => s + (n : ℂ)) (by fun_prop)
      (Or.inl (by exact_mod_cast (hwl l).ne'))).mul
      (DifferentiableAt.const_cpow (f := fun s : ℂ => (1 / 2 : ℂ) - s) (by fun_prop) (Or.inl hD0))).mul
      (Gt_diffAt K n h0 h1)
  have hFd : ∀ s, s.re < 1 → -1 < s.re → DifferentiableAt ℂ F s := by
    intro s h0 h1
    have : F = fun s => ∑ l ∈ Finset.range (n + 1), c l * Fl l s := funext hF
    rw [this]
    exact DifferentiableAt.fun_sum fun l _ => (differentiableAt_const _).mul (hFld l s h0 h1)
  -- norm bounds on the strip
  obtain ⟨Ml, hMl⟩ : ∃ Ml : ℕ → ℝ, ∀ l, Ml l = ((w + (l : ℝ) * z) ^ ((-1 / 4 : ℝ) + n) +
      (w + (l : ℝ) * z) ^ (ν + n)) * (D ^ ((1 / 2 : ℝ) - (-1 / 4)) + D ^ ((1 / 2 : ℝ) - ν)) := ⟨_, fun _ => rfl⟩
  have hMl0 : ∀ l, 0 ≤ Ml l := fun l => by rw [hMl]; have := hwl l; positivity
  have hFlb : ∀ l (s : ℂ), -1 / 4 ≤ s.re → s.re ≤ ν → s ≠ 0 →
      ‖Fl l s‖ ≤ Ml l * ‖G K n s‖ := by
    intro l s h1 h2 hs0
    rw [hFl, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hwl l),
      Complex.norm_cpow_eq_rpow_re_of_pos hDpos, Gt_eq K n hs0 (by linarith), hMl]
    have e1 : (s + (n : ℂ)).re = s.re + n := by simp
    have e2 : ((1 / 2 : ℂ) - s).re = 1 / 2 - s.re := by simp
    rw [e1, e2]
    have a1 := rpow_le_add (hwl l) (show (-1 / 4 : ℝ) + n ≤ s.re + n by linarith) (show s.re + n ≤ ν + n by linarith)
    have a2 := rpow_le_add hDpos (show (1 / 2 : ℝ) - ν ≤ 1 / 2 - s.re by linarith)
      (show 1 / 2 - s.re ≤ (1 / 2 : ℝ) - (-1 / 4) by linarith)
    have hp1 : 0 ≤ (w + (l : ℝ) * z) ^ (s.re + n) := Real.rpow_nonneg (hwl l).le _
    have hp2 : 0 ≤ D ^ (1 / 2 - s.re) := Real.rpow_nonneg hDpos.le _
    calc _ ≤ ((w + (l : ℝ) * z) ^ ((-1 / 4 : ℝ) + n) + (w + (l : ℝ) * z) ^ (ν + n)) *
          (D ^ ((1 / 2 : ℝ) - ν) + D ^ ((1 / 2 : ℝ) - (-1 / 4))) * ‖G K n s‖ := by
          gcongr
      _ = _ := by ring
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ∑ l ∈ Finset.range (n + 1), ‖c l‖ * Ml l := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; exact Finset.sum_nonneg fun l _ => mul_nonneg (norm_nonneg _) (hMl0 l)
  have hFb : ∀ s : ℂ, -1 / 4 ≤ s.re → s.re ≤ ν → s ≠ 0 → ‖F s‖ ≤ M * ‖G K n s‖ := by
    intro s h1 h2 hs0
    rw [hF, hM, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hFlb l s h1 h2 hs0) (norm_nonneg _)
  -- integrability on a line `Re s = σ`
  have hline : ∀ σ : ℝ, -1 / 4 ≤ σ → σ ≤ ν → σ ≠ 0 → ∀ M' : ℝ, 0 ≤ M' → ∀ g : ℂ → ℂ, (∀ s, s.re < 1 →
      -1 < s.re → DifferentiableAt ℂ g s) → (∀ s : ℂ, s.re = σ → ‖g s‖ ≤ M' * ‖G K n s‖) →
      Integrable (fun t : ℝ => g ((σ : ℂ) + (t : ℂ) * I)) := by
    intro σ h1 h2 hσ0 M' hM'0 g hgd hgb
    have hre : ∀ t : ℝ, ((σ : ℂ) + (t : ℂ) * I).re = σ := fun t => by simp
    have hcont : Continuous fun t : ℝ => g ((σ : ℂ) + (t : ℂ) * I) :=
      continuous_iff_continuousAt.2 fun t => (hgd _ (by rw [hre]; linarith) (by rw [hre]; linarith)).continuousAt.comp
        (by fun_prop : Continuous fun t : ℝ => (σ : ℂ) + (t : ℂ) * I).continuousAt
    refine integrable_of_bound hcont (mul_nonneg hM'0 hCd0) (by norm_num : (1 : ℝ) < 3 / 2) fun t ht => ?_
    have him : ((σ : ℂ) + (t : ℂ) * I).im = t := by simp
    have := hCd' ((σ : ℂ) + (t : ℂ) * I) (by rw [hre]; exact h1) (by rw [hre]; exact h2) (by rw [him]; exact ht)
    rw [him] at this
    calc _ ≤ M' * ‖G K n ((σ : ℂ) + (t : ℂ) * I)‖ := hgb _ (hre t)
      _ ≤ M' * (Cd * |t| ^ (-(3 / 2 : ℝ))) := mul_le_mul_of_nonneg_left this hM'0
      _ = _ := by ring
  have hne : ∀ σ : ℝ, σ ≠ 0 → ∀ t : ℝ, (σ : ℂ) + (t : ℂ) * I ≠ 0 := fun σ hσ t h => by
    have := congrArg Complex.re h; simp at this; exact hσ this
  have hFint : ∀ σ : ℝ, -1 / 4 ≤ σ → σ ≤ ν → σ ≠ 0 → Integrable (fun t : ℝ => F ((σ : ℂ) + (t : ℂ) * I)) :=
    fun σ h1 h2 hσ => hline σ h1 h2 hσ M hM0 F hFd (fun s hs => hFb s (by rw [hs]; exact h1) (by rw [hs]; exact h2)
      (fun h => by rw [h] at hs; simp at hs; exact hσ hs.symm))
  have hFlint : ∀ l, Integrable (fun t : ℝ => Fl l (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * I)) := fun l =>
    hline (-1 / 4) le_rfl (by linarith) (by norm_num) (Ml l) (hMl0 l) (Fl l) (hFld l) (fun s hs =>
      hFlb l s (by rw [hs]) (by rw [hs]; linarith) (fun h => by rw [h] at hs; norm_num at hs))
  -- the rectangle
  have hrect : ∀ T : ℝ, (∫ t in (-T)..T, F ((ν : ℂ) + (t : ℂ) * I)) -
      (∫ t in (-T)..T, F (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * I)) =
      I * ((∫ x in (-1 / 4 : ℝ)..ν, F ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
        ∫ x in (-1 / 4 : ℝ)..ν, F ((x : ℂ) + (T : ℂ) * I)) := by
    intro T
    have hd : DifferentiableOn ℂ F (Set.uIcc (-1 / 4) ν ×ℂ Set.uIcc (-T) T) := by
      intro s hs
      have h1 := (Complex.mem_reProdIm.mp hs).1
      rw [Set.uIcc_of_le (by linarith)] at h1
      exact (hFd s (by linarith [h1.2]) (by linarith [h1.1])).differentiableWithinAt
    have h := integral_boundary_rect_eq_zero_of_differentiableOn F ⟨-1 / 4, -T⟩ ⟨ν, T⟩ hd
    simp only [smul_eq_mul] at h
    exact alg h
  -- the horizontal sides
  have hhor : ∀ T : ℝ, 1 ≤ T → ∀ τ : ℝ, |τ| = T →
      ‖∫ x in (-1 / 4 : ℝ)..ν, F ((x : ℂ) + (τ : ℂ) * I)‖ ≤ M * (Cd * T ^ (-(3 / 2 : ℝ))) * (ν - (-1 / 4)) := by
    intro T hT τ hτ
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -1 / 4) (b := ν)
      (C := M * (Cd * T ^ (-(3 / 2 : ℝ)))) (f := fun x : ℝ => F ((x : ℂ) + (τ : ℂ) * I)) ?_
    · rwa [abs_of_pos (by linarith : (0 : ℝ) < ν - (-1 / 4))] at this
    intro x hx
    rw [Set.uIoc_of_le (by linarith)] at hx
    have hre : ((x : ℂ) + (τ : ℂ) * I).re = x := by simp
    have him : ((x : ℂ) + (τ : ℂ) * I).im = τ := by simp
    have hs0 : (x : ℂ) + (τ : ℂ) * I ≠ 0 := fun h => by
      have := congrArg Complex.im h; rw [him] at this; simp at this; rw [this] at hτ; simp at hτ; linarith
    have hg := hCd' ((x : ℂ) + (τ : ℂ) * I) (by rw [hre]; linarith [hx.1]) (by rw [hre]; exact hx.2)
      (by rw [him, hτ]; exact hT)
    rw [him, hτ] at hg
    exact (hFb _ (by rw [hre]; linarith [hx.1]) (by rw [hre]; exact hx.2) hs0).trans
      (mul_le_mul_of_nonneg_left hg hM0)
  have hHt : Tendsto (fun T : ℝ => (∫ x in (-1 / 4 : ℝ)..ν, F ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
      ∫ x in (-1 / 4 : ℝ)..ν, F ((x : ℂ) + (T : ℂ) * I)) atTop (𝓝 0) := by
    have hB : Tendsto (fun T : ℝ => 2 * (M * (Cd * T ^ (-(3 / 2 : ℝ))) * (ν - (-1 / 4)))) atTop (𝓝 0) := by
      have := ((((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).const_mul Cd).const_mul M).mul_const
        (ν - (-1 / 4))).const_mul 2
      simpa using this
    refine squeeze_zero_norm' ?_ hB
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    calc _ ≤ ‖∫ x in (-1 / 4 : ℝ)..ν, F ((x : ℂ) + ((-T : ℝ) : ℂ) * I)‖ +
          ‖∫ x in (-1 / 4 : ℝ)..ν, F ((x : ℂ) + (T : ℂ) * I)‖ := norm_sub_le _ _
      _ ≤ _ + _ := add_le_add (hhor T hT (-T) (by rw [abs_neg, abs_of_pos (by linarith)]))
          (hhor T hT T (abs_of_pos (by linarith)))
      _ = _ := by ring
  have hIq := hFint (-1 / 4) le_rfl (by linarith) (by norm_num)
  have hIν := hFint ν (by linarith) le_rfl hν0.ne'
  have hlimq := intervalIntegral_tendsto_integral hIq tendsto_neg_atTop_atBot tendsto_id
  have hlimν := intervalIntegral_tendsto_integral hIν tendsto_neg_atTop_atBot tendsto_id
  have hlim2 : Tendsto (fun T : ℝ => ∫ t in (-T)..T, F ((ν : ℂ) + (t : ℂ) * I)) atTop
      (𝓝 (∫ t : ℝ, F (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * I))) := by
    have := hlimq.add (hHt.const_mul I)
    rw [mul_zero, add_zero] at this
    refine this.congr (fun T => ?_)
    have := hrect T
    simp only [id]
    linear_combination -this
  have hEq : ∫ t : ℝ, F ((ν : ℂ) + (t : ℂ) * I) = ∫ t : ℝ, F (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * I) :=
    tendsto_nhds_unique hlimν hlim2
  -- linearity in `l`
  have hlin : ∑ l ∈ Finset.range (n + 1), c l * Kc (w + (l : ℝ) * z) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, F (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * I) := by
    have hK : ∀ l : ℕ, Kc (w + (l : ℝ) * z) = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, Fl l (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * I) := by
      intro l
      rw [hKc]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only
      rw [hFl, Gt_eq K n (hne _ (by norm_num) t) (by simp; norm_num), hD]
      rfl
    simp only [hK]
    have hsplit : ∫ t : ℝ, F (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * I) =
        ∑ l ∈ Finset.range (n + 1), c l * ∫ t : ℝ, Fl l (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * I) := by
      simp_rw [hF]
      rw [integral_finset_sum _ (fun l _ => (hFlint l).const_mul _)]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [integral_const_mul]
    rw [hsplit, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  -- the statement's integrand through `F`
  have hpt : ∀ t : ℝ, (∑ l ∈ Finset.range (n + 1), (((-1 : ℝ) ^ (n - l) * (n.choose l : ℝ) : ℝ) : ℂ) *
          (((w + (l : ℝ) * z : ℝ)) : ℂ) ^ ((((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) + (n : ℂ))) *
        ((|(discr K : ℝ)| : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
        ((Complex.Gammaℝ (1 - (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ nrRealPlaces K *
            Complex.Gammaℂ (1 - (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ nrComplexPlaces K) /
          ((Complex.Gammaℝ (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ nrRealPlaces K *
              Complex.Gammaℂ (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ nrComplexPlaces K) *
            ∏ j ∈ Finset.range (n + 1), ((((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) + (j : ℂ)))) = F ((ν : ℂ) + (t : ℂ) * I) := by
    intro t
    have hpS : (((1 / 2 - 1 / (2 * (n : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I) = (ν : ℂ) + (t : ℂ) * I := by rw [hν]
    rw [hpS, ← hD, hF, Finset.sum_mul, Finset.sum_mul]
    have hs0 := hne ν hν0.ne' t
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hFl, hc, Gt_eq K n hs0 (by simp; linarith)]
    unfold G
    ring
  refine ⟨hIν.congr (Eventually.of_forall fun t => (hpt t).symm), ?_⟩
  have hcK : ∑ l ∈ Finset.range (n + 1), (((-1 : ℝ) ^ (n - l) * (n.choose l : ℝ) : ℝ) : ℂ) * Kc (w + (l : ℝ) * z) =
      ∑ l ∈ Finset.range (n + 1), c l * Kc (w + (l : ℝ) * z) := Finset.sum_congr rfl fun l _ => by rw [hc]
  rw [hcK, hlin, ← hEq]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun t => (hpt t).symm)
