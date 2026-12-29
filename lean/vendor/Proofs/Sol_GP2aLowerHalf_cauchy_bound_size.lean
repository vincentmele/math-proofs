/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.cauchy_bound_size`, Prove2Me theorem 0d7db20c-ad6f-5ca8-b817-91a04b1a3e51
  https://prove2.me/theorems/0d7db20c-ad6f-5ca8-b817-91a04b1a3e51
Submission ba38d2f9-2c04-45af-bcdd-4c937fd8783f by vincentmele,
  submitted 2026-12-27 01:58 UTC, accepted 2026-12-27 02:04 UTC.
Statement by vincentmele, published 2026-12-26 21:04 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 02:04 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_cauchy_bound_size`;
  4 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Theorems.Thm_GP2aLowerHalf_p244a_coeff_integral

private lemma p244a_log_bound (v : ℂ) (hv : ‖v‖ ≤ 4 / 9) : ‖1 + v‖ ≤ Real.exp (v.re + ‖v‖ ^ 2) := by
  have hlt : ‖v‖ < 1 := by linarith
  have h1 : 1 + v ≠ 0 := by
    intro h
    have : v = -1 := by linear_combination h
    rw [this] at hlt
    simp at hlt
  have hpos : 0 < ‖1 + v‖ := norm_pos_iff.2 h1
  have h := Complex.norm_log_one_add_sub_self_le hlt
  have e1 : Real.log ‖1 + v‖ = (Complex.log (1 + v)).re := (Complex.log_re _).symm
  have e2 : (Complex.log (1 + v) - v).re ≤ ‖Complex.log (1 + v) - v‖ := Complex.re_le_norm _
  have e3 : ‖v‖ ^ 2 * (1 - ‖v‖)⁻¹ / 2 ≤ ‖v‖ ^ 2 := by
    have : (1 - ‖v‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    have h0 : 0 ≤ ‖v‖ ^ 2 := sq_nonneg _
    nlinarith
  rw [Complex.sub_re] at e2
  have hre : Real.log ‖1 + v‖ ≤ v.re + ‖v‖ ^ 2 := by linarith
  calc ‖1 + v‖ = Real.exp (Real.log ‖1 + v‖) := (Real.exp_log hpos).symm
    _ ≤ _ := Real.exp_le_exp.2 hre

private lemma p244a_cauchy (G : Polynomial ℂ) (R : ℕ) (r C : ℝ) (hr : 0 < r)
    (hG : ∀ θ : ℝ, ‖G.eval ((r : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ)))‖ ≤ C) :
    ‖G.coeff R‖ * r ^ R ≤ C := by
  set H : Polynomial ℂ := G.comp (Polynomial.C (r : ℂ) * Polynomial.X) with hH
  have hcoef : H.coeff R = G.coeff R * (r : ℂ) ^ R := by
    rw [hH, Polynomial.comp_C_mul_X_coeff]
  have hint := GP2aLowerHalf.p244a_coeff_integral H R
  have hev : ∀ θ : ℝ, H.eval (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ))) =
      G.eval ((r : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ))) := by
    intro θ
    rw [hH, Polynomial.eval_comp]
    simp
  have hn : ∀ θ : ℝ, ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-(R : ℝ) * θ : ℝ) : ℂ))‖ = 1 := by
    intro θ
    have : (2 * (Real.pi : ℂ) * Complex.I * ((-(R : ℝ) * θ : ℝ) : ℂ)) =
        (((2 * Real.pi * (-(R : ℝ) * θ) : ℝ) : ℂ)) * Complex.I := by push_cast; ring
    rw [this]; exact Complex.norm_exp_ofReal_mul_I _
  have hb : ‖∫ θ in (0 : ℝ)..1,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-(R : ℝ) * θ : ℝ) : ℂ)) *
        H.eval (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ)))‖ ≤ C := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun θ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-(R : ℝ) * θ : ℝ) : ℂ)) *
        H.eval (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ)))) (C := C)
      (fun θ _ => by
        show ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-(R : ℝ) * θ : ℝ) : ℂ)) *
          H.eval (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ)))‖ ≤ C
        rw [norm_mul, hn, one_mul, hev]
        exact hG θ)
    exact this.trans (by simp)
  rw [hint, hcoef, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at hb
  exact hb

private lemma p244a_ceil (κ : ℕ) : ⌈(κ : ℝ) / 2⌉ = (κ : ℤ) - ((κ / 2 : ℕ) : ℤ) := by
  obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' κ
  · subst hk
    have : 2 * k / 2 = k := by omega
    rw [this, Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith
  · subst hk
    have : (2 * k + 1) / 2 = k := by omega
    rw [this, Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith

private lemma p244a_A_bound (η : ℝ) (hη₀ : 0 < η) (hη₁ : η ≤ 1 / 3) (n' : ℕ) (hn' : 1 ≤ n')
    (z : Fin n' → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) (hsum : ‖∑ i, z i‖ ≤ 3 * η * n') (ρ : ℝ)
    (hρ₀ : 0 < ρ) (hρη : ρ ≤ η) (hρ4 : ρ ≤ 1 / 4) (m : ℕ) (hm : (m : ℝ) = ρ * n')
    (w : ℂ) (hw : ‖w‖ ≤ 1 / (3 * η)) :
    ‖∏ i, ((1 - (ρ : ℂ)) + (ρ : ℂ) * z i * w)‖ ≤
      Real.exp (4 / 3 * ρ * m + (m : ℝ) ^ 2 / (5 * η ^ 2 * n')) := by
  have h1ρ : 0 < 1 - ρ := by linarith
  have hnpos : (0 : ℝ) < n' := by exact_mod_cast hn'
  set s : ℝ := ρ / (1 - ρ) with hs
  set r : ℝ := 1 / (3 * η) with hr
  have hr0 : 0 < r := by positivity
  have hs0 : 0 ≤ s := by positivity
  have hsle : s ≤ ρ + 4 / 3 * ρ ^ 2 := by
    rw [hs, div_le_iff₀ h1ρ]
    nlinarith [sq_nonneg ρ, mul_pos hρ₀ hρ₀]
  have hsr : s * r ≤ 4 / 9 := by
    have : s ≤ 4 / 3 * ρ := by
      rw [hs, div_le_iff₀ h1ρ]; nlinarith
    calc s * r ≤ 4 / 3 * ρ * r := mul_le_mul_of_nonneg_right this hr0.le
      _ = 4 / 9 * (ρ / η) := by rw [hr]; field_simp; norm_num
      _ ≤ 4 / 9 * 1 := by
          gcongr
          rw [div_le_one hη₀]; exact hρη
      _ = 4 / 9 := by ring
  have hfac : ∀ i, ‖(1 - (ρ : ℂ)) + (ρ : ℂ) * z i * w‖ =
      (1 - ρ) * ‖1 + (s : ℂ) * z i * w‖ := by
    intro i
    have hne : ((1 - ρ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1ρ.ne'
    have : (1 - (ρ : ℂ)) + (ρ : ℂ) * z i * w = ((1 - ρ : ℝ) : ℂ) * (1 + (s : ℂ) * z i * w) := by
      rw [hs]; push_cast
      have : (1 - (ρ : ℂ)) ≠ 0 := by simpa using hne
      field_simp
    rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1ρ]
  have hvi : ∀ i, ‖(s : ℂ) * z i * w‖ ≤ s * r := by
    intro i
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
    calc s * ‖z i‖ * ‖w‖ ≤ s * 1 * r := by
          gcongr
          exact hz i
      _ = s * r := by ring
  have hprod : ‖∏ i, ((1 - (ρ : ℂ)) + (ρ : ℂ) * z i * w)‖ ≤
      (1 - ρ) ^ n' * Real.exp (∑ i, ((s : ℂ) * z i * w).re + ∑ i : Fin n', (s * r) ^ 2) := by
    rw [norm_prod]
    simp_rw [hfac]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg h1ρ.le _)
    rw [← Finset.sum_add_distrib, Real.exp_sum]
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
    refine (p244a_log_bound _ ((hvi i).trans hsr)).trans ?_
    refine Real.exp_le_exp.2 ?_
    have : ‖(s : ℂ) * z i * w‖ ^ 2 ≤ (s * r) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hvi i) 2
    linarith
  have hre : ∑ i, ((s : ℂ) * z i * w).re ≤ s * n' := by
    rw [← Complex.re_sum]
    have : ∑ i, (s : ℂ) * z i * w = ((s : ℂ) * w) * ∑ i, z i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
    calc s * ‖w‖ * ‖∑ i, z i‖ ≤ s * r * (3 * η * n') := by gcongr
      _ = s * n' := by rw [hr]; field_simp
  have hsq : ∑ i : Fin n', (s * r) ^ 2 = n' * (s * r) ^ 2 := by simp
  have hpow : (1 - ρ) ^ n' ≤ Real.exp (-(ρ * n')) := by
    have h0 : 1 - ρ ≤ Real.exp (-ρ) := by linarith [Real.add_one_le_exp (-ρ)]
    calc (1 - ρ) ^ n' ≤ Real.exp (-ρ) ^ n' := pow_le_pow_left₀ h1ρ.le h0 n'
      _ = Real.exp (-(ρ * n')) := by rw [← Real.exp_nat_mul]; congr 1; ring
  -- the quadratic term
  have hq : n' * (s * r) ^ 2 ≤ (m : ℝ) ^ 2 / (5 * η ^ 2 * n') := by
    have h5 : (m : ℝ) ^ 2 / (5 * η ^ 2 * n') = n' * ρ ^ 2 / (5 * η ^ 2) := by
      rw [hm]; field_simp
    rw [h5]
    have : (s * r) ^ 2 = ρ ^ 2 / (9 * η ^ 2 * (1 - ρ) ^ 2) := by
      rw [hs, hr]; field_simp; norm_num
    rw [this, ← mul_div_assoc]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    have h916 : 9 / 16 ≤ (1 - ρ) ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left h916 (pow_pos hη₀ 2).le
    nlinarith [pow_pos hη₀ 2]
  have hl : -(ρ * n') + s * n' ≤ 4 / 3 * ρ * m := by
    rw [hm]
    have : s * n' ≤ (ρ + 4 / 3 * ρ ^ 2) * n' := mul_le_mul_of_nonneg_right hsle hnpos.le
    nlinarith
  calc _ ≤ _ := hprod
    _ ≤ Real.exp (-(ρ * n')) * Real.exp (s * n' + n' * (s * r) ^ 2) := by
        refine mul_le_mul hpow (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (Real.exp_pos _).le
        rw [hsq] at *
        linarith
    _ = Real.exp (-(ρ * n') + s * n' + n' * (s * r) ^ 2) := by rw [← Real.exp_add]; ring_nf
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

theorem _root_.P2MRelease.sol_GP2aLowerHalf_cauchy_bound_size (η : ℝ) (hη₀ : 0 < η) (hη₁ : η ≤ 1 / 3) (n' : ℕ) (hn' : 1 ≤ n')
    (κ : ℕ) (z : Fin n' → ℂ) (ζ : Fin κ → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) (hζ : ∀ j, ‖ζ j‖ ≤ 1)
    (hsum : ‖∑ i, z i‖ ≤ 3 * η * n') (ρ : ℝ) (hρ₀ : 0 < ρ) (hρη : ρ ≤ η) (hρ4 : ρ ≤ 1 / 4)
    (m : ℕ) (hm : (m : ℝ) = ρ * n') :
    ‖((∏ i, (Polynomial.C (1 - (ρ : ℂ)) + Polynomial.C ((ρ : ℂ) * z i) * Polynomial.X)) *
        ∏ j, (Polynomial.C ((1 : ℂ) / 2) * (1 + Polynomial.C (ζ j) * Polynomial.X))).coeff (m + κ / 2)‖ ≤
      (3 * η) ^ ((m : ℤ) - ⌈(κ : ℝ) / 2⌉) *
        Real.exp (4 / 3 * ρ * m + (m : ℝ) ^ 2 / (5 * η ^ 2 * n')) := by
  set t : ℝ := 3 * η with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by rw [ht]; linarith
  set r : ℝ := 1 / t with hr
  have hr0 : 0 < r := by positivity
  have hr1 : 1 ≤ r := by rw [hr, le_div_iff₀ ht0]; linarith
  set E : ℝ := 4 / 3 * ρ * m + (m : ℝ) ^ 2 / (5 * η ^ 2 * n') with hE
  set G := (∏ i, (Polynomial.C (1 - (ρ : ℂ)) + Polynomial.C ((ρ : ℂ) * z i) * Polynomial.X)) *
        ∏ j, (Polynomial.C ((1 : ℂ) / 2) * (1 + Polynomial.C (ζ j) * Polynomial.X)) with hG
  have hpt : ∀ θ : ℝ, ‖G.eval ((r : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ)))‖ ≤
      r ^ κ * Real.exp E := by
    intro θ
    set w : ℂ := (r : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ)) with hw
    have hwn : ‖w‖ = r := by
      have : (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ)) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hw, norm_mul, this, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr0, mul_one]
    have hev : G.eval w = (∏ i, ((1 - (ρ : ℂ)) + (ρ : ℂ) * z i * w)) *
        ∏ j, ((1 / 2 : ℂ) * (1 + ζ j * w)) := by
      simp only [hG, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    rw [hev, norm_mul]
    have hA := p244a_A_bound η hη₀ hη₁ n' hn' z hz hsum ρ hρ₀ hρη hρ4 m hm w
      (by rw [hwn, hr, ht])
    have hB : ‖∏ j, ((1 / 2 : ℂ) * (1 + ζ j * w))‖ ≤ r ^ κ := by
      rw [norm_prod]
      calc ∏ j, ‖(1 / 2 : ℂ) * (1 + ζ j * w)‖ ≤ ∏ _j : Fin κ, r := by
            refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => ?_
            rw [norm_mul]
            have h1 : ‖(1 + ζ j * w)‖ ≤ 1 + r := by
              refine (norm_add_le _ _).trans ?_
              rw [norm_one, norm_mul, hwn]
              have := hζ j
              nlinarith
            have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
            rw [h2]
            linarith
        _ = r ^ κ := by simp
    exact mul_le_mul hA hB (norm_nonneg _) (Real.exp_pos _).le |>.trans_eq (by ring)
  have hc := p244a_cauchy G (m + κ / 2) r _ hr0 hpt
  have hexp : (t : ℝ) ^ ((m : ℤ) - ⌈(κ : ℝ) / 2⌉) = r ^ κ / r ^ (m + κ / 2) := by
    rw [p244a_ceil]
    have : ((m : ℤ) - ((κ : ℤ) - ((κ / 2 : ℕ) : ℤ))) = ((m + κ / 2 : ℕ) : ℤ) - (κ : ℤ) := by
      push_cast; ring
    rw [this, zpow_sub₀ ht0.ne', zpow_natCast, zpow_natCast, hr, one_div, inv_pow, inv_pow]
    field_simp
  rw [hexp]
  have hRpos : 0 < r ^ (m + κ / 2) := pow_pos hr0 _
  rw [div_mul_eq_mul_div, le_div_iff₀ hRpos]
  calc ‖G.coeff (m + κ / 2)‖ * r ^ (m + κ / 2) ≤ r ^ κ * Real.exp E := hc
    _ = _ := by ring
