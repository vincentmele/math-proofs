import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
import Definitions.Def_CarmichaelShortT11
set_option autoImplicit false

open Real Filter
open scoped Topology
open CarmichaelShort



-- (definitions imported from Definitions.Def_CarmichaelShortT11)


namespace CarmichaelShort.T11

theorem fb_cpow_norm_le (n : ℕ) (ω : ℝ) : ‖((n : ℂ)) ^ ((ω : ℂ) * Complex.I)‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · by_cases hω : (ω : ℂ) * Complex.I = 0
    · simp [hω]
    · rw [Nat.cast_zero, Complex.zero_cpow hω]; simp
  · rw [Complex.norm_natCast_cpow_of_pos hn]; simp

theorem fb_cpow_norm_eq (n : ℕ) (hn : 0 < n) (ω : ℝ) : ‖((n : ℂ)) ^ ((ω : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_natCast_cpow_of_pos hn]; simp

theorem fb_cpow_re (n : ℕ) (hn : 0 < n) (ω : ℝ) :
    (((n : ℂ)) ^ ((ω : ℂ) * Complex.I)).re = Real.cos (ω * Real.log n) := by
  have hne : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Complex.cpow_def_of_ne_zero hne]
  have : Complex.log (n : ℂ) * ((ω : ℂ) * Complex.I) = ((Real.log n * ω : ℝ) : ℂ) * Complex.I := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (by positivity)]
    push_cast; ring
  rw [this, Complex.exp_ofReal_mul_I_re]
  rw [mul_comm]

theorem fb_w_norm_le {L' : ℕ} (ϑ : DirichletCharacter ℂ L') (a : ZMod L') (n : ℕ) (ω : ℝ) :
    ‖ϑ a * ((n : ℂ) ^ ((ω : ℂ) * Complex.I))‖ ≤ 1 := by
  rw [norm_mul]
  calc ‖ϑ a‖ * ‖((n : ℂ)) ^ ((ω : ℂ) * Complex.I)‖ ≤ 1 * 1 :=
        mul_le_mul (DirichletCharacter.norm_le_one ϑ a) (fb_cpow_norm_le n ω) (norm_nonneg _)
          zero_le_one
    _ = 1 := by norm_num

theorem fb_key (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    ‖(((1 - ρ : ℝ) : ℂ) + (ρ : ℂ) * w)‖ ≤ Real.exp (-(ρ * (1 - ρ) * (1 - w.re))) := by
  have hw2 : w.re ^ 2 + w.im ^ 2 ≤ 1 := by
    have h1 : ‖w‖ ^ 2 ≤ 1 := by
      have := norm_nonneg w
      nlinarith
    rw [Complex.sq_norm, Complex.normSq_apply] at h1
    nlinarith
  have hsq : ‖(((1 - ρ : ℝ) : ℂ) + (ρ : ℂ) * w)‖ ^ 2 ≤
      Real.exp (-(ρ * (1 - ρ) * (1 - w.re))) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, ← Real.exp_nat_mul]
    have e1 : (((1 - ρ : ℝ) : ℂ) + (ρ : ℂ) * w).re = (1 - ρ) + ρ * w.re := by simp
    have e2 : (((1 - ρ : ℝ) : ℂ) + (ρ : ℂ) * w).im = ρ * w.im := by simp
    rw [e1, e2]
    have h3 : (1 : ℝ) - 2 * (ρ * (1 - ρ) * (1 - w.re)) ≤
        Real.exp (-(2 * (ρ * (1 - ρ) * (1 - w.re)))) := by
      have := Real.add_one_le_exp (-(2 * (ρ * (1 - ρ) * (1 - w.re))))
      linarith
    have h4 : ((2 : ℕ) : ℝ) * (-(ρ * (1 - ρ) * (1 - w.re))) =
        -(2 * (ρ * (1 - ρ) * (1 - w.re))) := by push_cast; ring
    rw [h4]
    have h5 : ρ ^ 2 * (w.re ^ 2 + w.im ^ 2) ≤ ρ ^ 2 :=
      by nlinarith [sq_nonneg ρ]
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le (by norm_num)).1 hsq

theorem fb_factor_le_one (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    ‖(((1 - ρ : ℝ) : ℂ) + (ρ : ℂ) * w)‖ ≤ 1 := by
  refine (fb_key ρ hρ0 hρ1 w hw).trans ?_
  rw [Real.exp_le_one_iff]
  have : w.re ≤ 1 := (Complex.re_le_norm w).trans hw
  have : 0 ≤ ρ * (1 - ρ) * (1 - w.re) := by
    apply mul_nonneg (mul_nonneg hρ0 (by linarith)) (by linarith)
  linarith

theorem fb_q_le_one (w : ℂ) (hw : ‖w‖ ≤ 1) : ‖(1 + w) / 2‖ ≤ 1 := by
  rw [norm_div]
  have : ‖(1 + w)‖ ≤ 2 := by
    calc ‖(1 + w)‖ ≤ ‖(1 : ℂ)‖ + ‖w‖ := norm_add_le _ _
      _ ≤ 2 := by simp; linarith
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h2]
  rw [div_le_one (by norm_num)]
  exact this

theorem fb_qprod_le_one {L' : ℕ} {k : ℕ} (qs : Fin k → ℕ) (ϑ : DirichletCharacter ℂ L') (ω : ℝ) :
    ∏ j, ‖(1 + ϑ (qs j : ZMod L') * (((qs j : ℕ) : ℂ) ^ ((ω : ℂ) * Complex.I))) / 2‖ ≤ 1 := by
  apply Finset.prod_le_one (fun j _ => norm_nonneg _)
  intro j _
  exact fb_q_le_one _ (fb_w_norm_le ϑ _ _ ω)

theorem fb_Fth_norm {L' : ℕ} (P' : Finset ℕ) {k : ℕ} (qs : Fin k → ℕ) (ρ : ℝ)
    (ϑ : DirichletCharacter ℂ L') (ω : ℝ) :
    ‖Fth P' qs ρ ϑ ω‖ =
      (∏ p ∈ P', ‖(((1 - ρ : ℝ) : ℂ) + (ρ : ℂ) * (ϑ (p : ZMod L') * ((p : ℂ) ^ ((ω : ℂ) * Complex.I))))‖) *
        ∏ j, ‖(1 + ϑ (qs j : ZMod L') * (((qs j : ℕ) : ℂ) ^ ((ω : ℂ) * Complex.I))) / 2‖ := by
  unfold Fth
  rw [norm_mul, norm_prod, norm_prod]

theorem fb_Pprod_le_one {L' : ℕ} (P' : Finset ℕ) (ρ : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (ϑ : DirichletCharacter ℂ L') (ω : ℝ) :
    ∏ p ∈ P', ‖(((1 - ρ : ℝ) : ℂ) + (ρ : ℂ) * (ϑ (p : ZMod L') * ((p : ℂ) ^ ((ω : ℂ) * Complex.I))))‖
      ≤ 1 := by
  apply Finset.prod_le_one (fun j _ => norm_nonneg _)
  intro p _
  exact fb_factor_le_one ρ hρ0 hρ1 _ (fb_w_norm_le ϑ _ _ ω)

theorem fb_norm_le_one {L' : ℕ} [NeZero L'] (P' : Finset ℕ) {k : ℕ} (qs : Fin k → ℕ) (ρ : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (ϑ : DirichletCharacter ℂ L') (ω : ℝ) :
    ‖Fth P' qs ρ ϑ ω‖ ≤ 1 := by
  rw [fb_Fth_norm]
  calc _ ≤ 1 * 1 := mul_le_mul (fb_Pprod_le_one P' ρ hρ0 hρ1 ϑ ω) (fb_qprod_le_one qs ϑ ω)
        (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) zero_le_one
    _ = 1 := by norm_num

theorem fb_q {L' : ℕ} [NeZero L'] (P' : Finset ℕ) {k : ℕ} (qs : Fin k → ℕ) (ρ : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (ϑ : DirichletCharacter ℂ L') (ω : ℝ) :
    ‖Fth P' qs ρ ϑ ω‖ ≤
      ∏ j, ‖(1 + ϑ (qs j : ZMod L') * (((qs j : ℕ) : ℂ) ^ ((ω : ℂ) * Complex.I))) / 2‖ := by
  rw [fb_Fth_norm]
  calc _ ≤ 1 * ∏ j, ‖(1 + ϑ (qs j : ZMod L') * (((qs j : ℕ) : ℂ) ^ ((ω : ℂ) * Complex.I))) / 2‖ :=
        mul_le_mul_of_nonneg_right (fb_Pprod_le_one P' ρ hρ0 hρ1 ϑ ω)
          (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
    _ = _ := one_mul _

theorem fb_nontrivial {L' : ℕ} [NeZero L'] (P' : Finset ℕ) {k : ℕ} (qs : Fin k → ℕ) (ρ : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (ϑ : DirichletCharacter ℂ L') (ω : ℝ) :
    ‖Fth P' qs ρ ϑ ω‖ ≤
      Real.exp (-(ρ * (1 - ρ) * ∑ p ∈ P',
        (1 - (ϑ (p : ZMod L') * ((p : ℂ) ^ ((ω : ℂ) * Complex.I))).re))) := by
  rw [fb_Fth_norm]
  have hP : ∏ p ∈ P', ‖(((1 - ρ : ℝ) : ℂ) + (ρ : ℂ) * (ϑ (p : ZMod L') * ((p : ℂ) ^ ((ω : ℂ) * Complex.I))))‖
      ≤ Real.exp (-(ρ * (1 - ρ) * ∑ p ∈ P',
        (1 - (ϑ (p : ZMod L') * ((p : ℂ) ^ ((ω : ℂ) * Complex.I))).re))) := by
    calc _ ≤ ∏ p ∈ P', Real.exp (-(ρ * (1 - ρ) *
          (1 - (ϑ (p : ZMod L') * ((p : ℂ) ^ ((ω : ℂ) * Complex.I))).re))) :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _)
            (fun p _ => fb_key ρ hρ0 hρ1 _ (fb_w_norm_le ϑ _ _ ω))
      _ = _ := by
          rw [← Real.exp_sum]
          congr 1
          rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
  calc _ ≤ _ * 1 := mul_le_mul_of_nonneg_left (fb_qprod_le_one qs ϑ ω) (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
    _ ≤ _ := by rw [mul_one]; exact hP

theorem fb_trig (v : ℝ) :
    8 * (|v - round v|) ^ 2 ≤ 1 - Real.cos (2 * Real.pi * v) := by
  set t := v - round v with ht
  have hv : v = t + (round v : ℤ) := by rw [ht]; ring
  have hcos : Real.cos (2 * Real.pi * v) = Real.cos (2 * Real.pi * t) := by
    have : 2 * Real.pi * v = 2 * Real.pi * t + (round v : ℤ) * (2 * Real.pi) := by
      conv_lhs => rw [hv]
      ring
    rw [this, Real.cos_add_int_mul_two_pi]
  rw [hcos]
  have h2 : Real.cos (2 * Real.pi * t) = 1 - 2 * Real.sin (Real.pi * t) ^ 2 := by
    have : 2 * Real.pi * t = 2 * (Real.pi * t) := by ring
    rw [this, Real.cos_two_mul, Real.cos_sq']
    ring
  rw [h2]
  have habs : |t| ≤ 1 / 2 := abs_sub_round v
  have hsin : 2 * |t| ≤ |Real.sin (Real.pi * t)| := by
    have hπ := Real.pi_pos
    have hnn : 0 ≤ Real.pi * |t| := by positivity
    have hle : Real.pi * |t| ≤ Real.pi / 2 := by nlinarith
    have h := Real.mul_le_sin hnn hle
    have e : 2 / Real.pi * (Real.pi * |t|) = 2 * |t| := by field_simp
    rw [e] at h
    rcases le_total 0 t with ht0 | ht0
    · rw [abs_of_nonneg ht0] at h ⊢
      exact h.trans (le_abs_self _)
    · rw [abs_of_nonpos ht0] at h
      have : Real.pi * -t = -(Real.pi * t) := by ring
      rw [this, Real.sin_neg] at h
      rw [abs_of_nonpos ht0]
      exact h.trans (neg_le_abs _)
  have hsq : (2 * |t|) ^ 2 ≤ Real.sin (Real.pi * t) ^ 2 := by
    rw [← sq_abs (Real.sin (Real.pi * t))]
    exact pow_le_pow_left₀ (by positivity) hsin 2
  have : (2 * |t|) ^ 2 = 4 * |t| ^ 2 := by ring
  nlinarith

theorem fb_trivial {L' : ℕ} [NeZero L'] (P' : Finset ℕ) {k : ℕ} (qs : Fin k → ℕ) (ρ : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hP : ∀ p ∈ P', p.Prime ∧ Nat.Coprime p L') (ω : ℝ) :
    ‖Fth P' qs ρ (1 : DirichletCharacter ℂ L') ω‖ ≤
      Real.exp (-(8 * ρ * (1 - ρ) * ∑ p ∈ P',
        distNearestInt (ω * Real.log p / (2 * Real.pi)) ^ 2)) := by
  rw [fb_Fth_norm]
  have hfac : ∀ p ∈ P', ‖(((1 - ρ : ℝ) : ℂ) + (ρ : ℂ) *
      ((1 : DirichletCharacter ℂ L') (p : ZMod L') * ((p : ℂ) ^ ((ω : ℂ) * Complex.I))))‖ ≤
      Real.exp (-(8 * ρ * (1 - ρ) * distNearestInt (ω * Real.log p / (2 * Real.pi)) ^ 2)) := by
    intro p hp
    obtain ⟨hpp, hcop⟩ := hP p hp
    have hunit : IsUnit (p : ZMod L') := (ZMod.isUnit_iff_coprime p L').2 hcop
    rw [MulChar.one_apply hunit, one_mul]
    refine (fb_key ρ hρ0 hρ1 _ (by rw [fb_cpow_norm_eq p hpp.pos]) ).trans ?_
    apply Real.exp_le_exp.2
    rw [fb_cpow_re p hpp.pos]
    have ht := fb_trig (ω * Real.log p / (2 * Real.pi))
    have e : 2 * Real.pi * (ω * Real.log p / (2 * Real.pi)) = ω * Real.log p := by
      field_simp
    rw [e] at ht
    unfold distNearestInt
    have hρ : 0 ≤ ρ * (1 - ρ) := mul_nonneg hρ0 (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left ht hρ]
  have hP' : ∏ p ∈ P', ‖(((1 - ρ : ℝ) : ℂ) + (ρ : ℂ) *
      ((1 : DirichletCharacter ℂ L') (p : ZMod L') * ((p : ℂ) ^ ((ω : ℂ) * Complex.I))))‖ ≤
      Real.exp (-(8 * ρ * (1 - ρ) * ∑ p ∈ P',
        distNearestInt (ω * Real.log p / (2 * Real.pi)) ^ 2)) := by
    calc _ ≤ ∏ p ∈ P', Real.exp (-(8 * ρ * (1 - ρ) *
          distNearestInt (ω * Real.log p / (2 * Real.pi)) ^ 2)) :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) hfac
      _ = _ := by
          rw [← Real.exp_sum]
          congr 1
          rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
  calc _ ≤ _ * 1 := mul_le_mul_of_nonneg_left (fb_qprod_le_one qs _ ω)
        (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
    _ ≤ _ := by rw [mul_one]; exact hP'

end CarmichaelShort.T11


namespace CarmichaelShort.T11

theorem reg_cpow_norm (p : ℕ) (hp : 0 < p) (ω : ℝ) :
    ‖(p : ℂ) ^ ((ω : ℂ) * Complex.I)‖ = 1 := by
  have h : (p : ℂ) = ((p : ℝ) : ℂ) := by simp
  rw [h, Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hp)]
  simp

theorem reg_cpow_cont (p : ℕ) (hp : 0 < p) : Continuous fun ω : ℝ => (p : ℂ) ^ ((ω : ℂ) * Complex.I) := by
  apply Continuous.const_cpow (by fun_prop)
  left
  exact_mod_cast hp.ne'

theorem reg_term_le {f : ℕ} (χ : DirichletCharacter ℂ f) (p : ℕ) (hp : 0 < p) (ω : ℝ) :
    ‖χ (p : ZMod f) * ((p : ℂ) ^ ((ω : ℂ) * Complex.I))‖ ≤ 1 := by
  rw [norm_mul, reg_cpow_norm p hp, mul_one]
  exact DirichletCharacter.norm_le_one χ _

theorem reg_Fth_cont {L' : ℕ} (P' : Finset ℕ) {k : ℕ} (qs : Fin k → ℕ) (ρ : ℝ)
    (hP : ∀ p ∈ P', 0 < p) (hq : ∀ j, 0 < qs j) (ϑ : DirichletCharacter ℂ L') :
    Continuous fun ω : ℝ => Fth P' qs ρ ϑ ω := by
  unfold Fth
  apply Continuous.mul
  · apply continuous_finset_prod
    intro p hp
    exact continuous_const.add (continuous_const.mul (continuous_const.mul (reg_cpow_cont p (hP p hp))))
  · apply continuous_finset_prod
    intro j _
    exact (continuous_const.add (continuous_const.mul (reg_cpow_cont _ (hq j)))).div_const _

theorem reg_Gint_cont {L' : ℕ} (P' : Finset ℕ) {k : ℕ} (qs : Fin k → ℕ) (ρ ℓ h : ℝ) (Φ : ℝ → ℝ)
    (hΦc : Continuous Φ) (hP : ∀ p ∈ P', 0 < p) (hq : ∀ j, 0 < qs j) (ϑ : DirichletCharacter ℂ L') :
    Continuous fun ω : ℝ => Gint P' qs ρ ℓ h Φ ϑ ω := by
  unfold Gint
  apply Continuous.mul
  · exact (Complex.continuous_ofReal.comp hΦc).mul (by fun_prop)
  · exact reg_Fth_cont P' qs ρ hP hq ϑ

theorem reg_Gint_norm {L' : ℕ} (P' : Finset ℕ) {k : ℕ} (qs : Fin k → ℕ) (ρ ℓ h : ℝ) (Φ : ℝ → ℝ)
    (ϑ : DirichletCharacter ℂ L') (ω : ℝ) :
    ‖Gint P' qs ρ ℓ h Φ ϑ ω‖ = |Φ ω| * ‖Fth P' qs ρ ϑ ω‖ := by
  unfold Gint
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have : ‖Complex.exp (-(Complex.I * ω * (ℓ + h / 2)))‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  rw [this, mul_one]

theorem reg_Gint_int {L' : ℕ} [NeZero L'] (P' : Finset ℕ) {k : ℕ} (qs : Fin k → ℕ) (ρ ℓ h : ℝ) (Φ : ℝ → ℝ)
    (hΦc : Continuous Φ) (hΦi : MeasureTheory.Integrable Φ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hP : ∀ p ∈ P', 0 < p) (hq : ∀ j, 0 < qs j)
    (ϑ : DirichletCharacter ℂ L') :
    MeasureTheory.Integrable fun ω : ℝ => Gint P' qs ρ ℓ h Φ ϑ ω := by
  refine MeasureTheory.Integrable.mono' hΦi.abs (reg_Gint_cont P' qs ρ ℓ h Φ hΦc hP hq ϑ).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall (fun ω => ?_)
  rw [reg_Gint_norm]
  have := fb_norm_le_one P' qs ρ hρ0 hρ1 ϑ ω
  calc |Φ ω| * ‖Fth P' qs ρ ϑ ω‖ ≤ |Φ ω| * 1 := by gcongr
    _ = |Φ ω| := mul_one _

theorem reg_exc_meas (P : Finset ℕ) (T η : ℝ) (χ : Σ f : ℕ, DirichletCharacter ℂ f)
    (hP : ∀ p ∈ P, 0 < p) : MeasurableSet (exceptionalSet' P T η χ) := by
  have hc : Continuous fun ω : ℝ => cellSum P χ ω := by
    unfold cellSum
    apply continuous_finset_sum
    intro p hp
    exact continuous_const.mul (reg_cpow_cont p (hP p hp))
  have hE : MeasurableSet (exceptionalSet P T η χ) := by
    unfold exceptionalSet
    have h1 : MeasurableSet {ω : ℝ | |ω| ≤ T} :=
      (isClosed_le continuous_abs continuous_const).measurableSet
    have h2 : MeasurableSet {ω : ℝ | η * (P.card : ℝ) ≤ ‖cellSum P χ ω‖} :=
      (isClosed_le continuous_const hc.norm).measurableSet
    exact h1.inter h2
  unfold exceptionalSet'
  split_ifs
  · have h3 : MeasurableSet {ω : ℝ | (40 : ℝ) ≤ |ω|} :=
      (isClosed_le continuous_const continuous_abs).measurableSet
    exact hE.inter h3
  · exact hE

end CarmichaelShort.T11

namespace CarmichaelShort.T11

theorem reg_num4 (ρ η N' N k : ℝ) (hρ0 : 0 < ρ) (hρ : ρ ≤ η / 4) (hη0 : 0 < η) (hη3 : η ≤ 1 / 3)
    (hN : N ≤ N' + k) (hk0 : 0 ≤ k) (hk : 5 * k ≤ η * N') :
    (1 - 2 * η) * (ρ * N') ≤ ρ * (1 - ρ) * (N' - η * N - k) := by
  have hN'0 : 0 ≤ N' := by
    by_contra h
    push_neg at h
    have := mul_neg_of_pos_of_neg hη0 h
    linarith
  have ha : (1 - η) * N' - (1 + η) * k ≤ N' - η * N - k := by nlinarith
  have hb : (1 + η) * k ≤ (1 + η) * (η * N' / 5) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    linarith
  have hb2 : N' * (1 - η - η * (1 + η) / 5) ≤ N' - η * N - k := by nlinarith
  have hbpos : 0 ≤ 1 - η - η * (1 + η) / 5 := by nlinarith
  have hpoly : 1 - 2 * η ≤ (1 - η / 4) * (1 - η - η * (1 + η) / 5) := by nlinarith [mul_pos hη0 hη0]
  have ha0 : 0 ≤ N' - η * N - k := le_trans (mul_nonneg hN'0 hbpos) hb2
  have h1 : (1 - η / 4) * (N' * (1 - η - η * (1 + η) / 5)) ≤ (1 - ρ) * (N' - η * N - k) := by
    have : (1 - η / 4) * (N' * (1 - η - η * (1 + η) / 5)) ≤ (1 - η / 4) * (N' - η * N - k) :=
      mul_le_mul_of_nonneg_left hb2 (by linarith)
    refine this.trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) ha0
  have h2 : (1 - 2 * η) * N' ≤ (1 - ρ) * (N' - η * N - k) := by
    refine le_trans ?_ h1
    have := mul_le_mul_of_nonneg_right hpoly hN'0
    nlinarith
  have := mul_le_mul_of_nonneg_left h2 hρ0.le
  nlinarith

theorem reg_num2 (ρ N' c3 R Λ ℓ ω E : ℝ) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 2) (hN : 0 < N') (hc3 : 0 < c3)
    (hR : 0 < R) (hΛ : 0 < Λ) (hℓ : 0 < ℓ)
    (hω : 1 / (10 * Λ) ≤ |ω|) (hSp : c3 * N' * ω ^ 2 / R ^ 2 ≤ E)
    (hH2 : Real.log (200 * ℓ) ≤ c3 * (ρ * N') / (25 * (R * Λ) ^ 2)) :
    Real.exp (-(8 * ρ * (1 - ρ) * E)) ≤ 1 / (200 * ℓ) := by
  have hω2 : 1 / (100 * Λ ^ 2) ≤ ω ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hω 2
    rw [sq_abs] at this
    refine le_trans (le_of_eq ?_) this
    field_simp
    norm_num
  have hE1 : c3 * N' * (1 / (100 * Λ ^ 2)) / R ^ 2 ≤ E := by
    refine le_trans ?_ hSp
    gcongr
  have hE0 : 0 ≤ c3 * N' * (1 / (100 * Λ ^ 2)) / R ^ 2 := by positivity
  have hEnn : 0 ≤ E := le_trans hE0 hE1
  have h4 : 4 * ρ * E ≤ 8 * ρ * (1 - ρ) * E := by
    have : 0 ≤ ρ * E := mul_nonneg hρ0.le hEnn
    nlinarith
  have h5 : c3 * (ρ * N') / (25 * (R * Λ) ^ 2) ≤ 4 * ρ * E := by
    have : 4 * ρ * (c3 * N' * (1 / (100 * Λ ^ 2)) / R ^ 2) ≤ 4 * ρ * E :=
      mul_le_mul_of_nonneg_left hE1 (by positivity)
    refine le_trans (le_of_eq ?_) this
    field_simp
    ring
  have hA : Real.log (200 * ℓ) ≤ 8 * ρ * (1 - ρ) * E := by linarith
  calc Real.exp (-(8 * ρ * (1 - ρ) * E)) ≤ Real.exp (-Real.log (200 * ℓ)) :=
        Real.exp_le_exp.2 (by linarith)
    _ = 1 / (200 * ℓ) := by
        rw [Real.exp_neg, Real.exp_log (by positivity), one_div]

theorem reg_sq_le_exp (J : ℝ) (hJ : 4 ≤ J) : (J + 1) ^ 2 ≤ Real.exp J := by
  have h1 : Real.exp (J / 2) ^ 2 = Real.exp J := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h2 := Real.quadratic_le_exp_of_nonneg (x := J / 2) (by linarith)
  have h3 : J + 1 ≤ Real.exp (J / 2) := by nlinarith
  rw [← h1]
  exact pow_le_pow_left₀ (by linarith) h3 2

theorem reg_num5 (J D ℓ h m Tint : ℝ) (hJ : 4 ≤ J) (heJ : Real.exp J = 10 ^ 6 * D * ℓ / h)
    (hD1 : 1 ≤ D) (hℓ : 0 < ℓ) (hh0 : 0 < h) (hm0 : 0 ≤ m) (hmD : m ≤ D)
    (hTail : Tint ≤ 10 ^ 3 * (J + 1) ^ 2 * Real.exp (-(2 * J))) :
    m * Tint ≤ h / (10 ^ 3 * ℓ) := by
  have hsq := reg_sq_le_exp J hJ
  have he2 : Real.exp (-(2 * J)) = Real.exp (-J) * Real.exp (-J) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexJ : Real.exp J * Real.exp (-J) = 1 := by rw [← Real.exp_add]; simp
  have hb : 10 ^ 3 * (J + 1) ^ 2 * Real.exp (-(2 * J)) ≤ 10 ^ 3 * Real.exp (-J) := by
    rw [he2]
    have : (J + 1) ^ 2 * Real.exp (-J) ≤ Real.exp J * Real.exp (-J) :=
      mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
    nlinarith [Real.exp_pos (-J)]
  have hexneg : Real.exp (-J) = h / (10 ^ 6 * D * ℓ) := by
    rw [Real.exp_neg, heJ]
    field_simp
  have hbound : 10 ^ 3 * Real.exp (-J) = h / (10 ^ 3 * D * ℓ) := by
    rw [hexneg]
    field_simp
  have hpos : 0 ≤ h / (10 ^ 3 * D * ℓ) := by positivity
  have h1 : m * Tint ≤ D * (h / (10 ^ 3 * D * ℓ)) := by
    have : Tint ≤ h / (10 ^ 3 * D * ℓ) := by rw [← hbound]; exact hTail.trans hb
    calc m * Tint ≤ m * (h / (10 ^ 3 * D * ℓ)) := mul_le_mul_of_nonneg_left this hm0
      _ ≤ D * (h / (10 ^ 3 * D * ℓ)) := mul_le_mul_of_nonneg_right hmD hpos
  refine h1.trans (le_of_eq ?_)
  have : D ≠ 0 := by positivity
  field_simp

theorem reg_cell (P P' : Finset ℕ) (k : ℕ) (hPP : P' ⊆ P) (hcard : P.card ≤ P'.card + k)
    (hP : ∀ p ∈ P, 0 < p) (η ω : ℝ) {L' : ℕ} (ϑ : DirichletCharacter ℂ L')
    (χ : Σ f : ℕ, DirichletCharacter ℂ f)
    (hχ : ∀ p ∈ P', ϑ (p : ZMod L') = χ.2 (p : ZMod χ.1))
    (hne : ‖cellSum P χ ω‖ < η * P.card) :
    (P'.card : ℝ) - η * P.card - k ≤
      ∑ p ∈ P', (1 - (ϑ (p : ZMod L') * ((p : ℂ) ^ ((ω : ℂ) * Complex.I))).re) := by
  have hs : ∑ p ∈ P', (1 - (ϑ (p : ZMod L') * ((p : ℂ) ^ ((ω : ℂ) * Complex.I))).re) =
      (P'.card : ℝ) - (∑ p ∈ P', χ.2 (p : ZMod χ.1) * ((p : ℂ) ^ ((ω : ℂ) * Complex.I))).re := by
    rw [Finset.sum_sub_distrib, Complex.re_sum]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    apply Finset.sum_congr rfl
    intro p hp
    rw [hχ p hp]
  rw [hs]
  have hsplit := Finset.sum_sdiff hPP (f := fun p : ℕ => χ.2 (p : ZMod χ.1) * ((p : ℂ) ^ ((ω : ℂ) * Complex.I)))
  have hrest : ‖∑ p ∈ P \ P', χ.2 (p : ZMod χ.1) * ((p : ℂ) ^ ((ω : ℂ) * Complex.I))‖ ≤ k := by
    refine (norm_sum_le _ _).trans ?_
    have : ∑ p ∈ P \ P', ‖χ.2 (p : ZMod χ.1) * ((p : ℂ) ^ ((ω : ℂ) * Complex.I))‖ ≤
        ∑ p ∈ P \ P', (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      exact reg_term_le χ.2 p (hP p (Finset.mem_sdiff.1 hp).1) ω
    refine this.trans ?_
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [Finset.card_sdiff_of_subset hPP]
    have : P.card - P'.card ≤ k := by omega
    exact_mod_cast this
  have hnorm : ‖∑ p ∈ P', χ.2 (p : ZMod χ.1) * ((p : ℂ) ^ ((ω : ℂ) * Complex.I))‖ ≤
      ‖cellSum P χ ω‖ + k := by
    have e : ∑ p ∈ P', χ.2 (p : ZMod χ.1) * ((p : ℂ) ^ ((ω : ℂ) * Complex.I)) =
        cellSum P χ ω - ∑ p ∈ P \ P', χ.2 (p : ZMod χ.1) * ((p : ℂ) ^ ((ω : ℂ) * Complex.I)) := by
      unfold cellSum
      rw [← hsplit]; ring
    rw [e]
    exact (norm_sub_le _ _).trans (by linarith)
  have hre := Complex.re_le_norm (∑ p ∈ P', χ.2 (p : ZMod χ.1) * ((p : ℂ) ^ ((ω : ℂ) * Complex.I)))
  linarith

end CarmichaelShort.T11

namespace CarmichaelShort.T11

open Classical in
noncomputable def reg_g2 {L' : ℕ} (ϑ : DirichletCharacter ℂ L') (h ℓ : ℝ) : ℝ → ℝ :=
  fun ω => if ϑ = 1 then
    (Set.Icc (-40 : ℝ) 40).indicator (fun _ => h / 2 * (1 / (200 * ℓ))) ω else 0

noncomputable def reg_g3 {L' : ℕ} (P : Finset ℕ) {k : ℕ} (qs : Fin k → ℕ) (T η h : ℝ)
    (Fm : DirichletCharacter ℂ L' → (Σ f : ℕ, DirichletCharacter ℂ f))
    (ϑ : DirichletCharacter ℂ L') : ℝ → ℝ :=
  (exceptionalSet' P T η (Fm ϑ)).indicator (fun ω =>
    h / 2 * ∏ j, ‖(1 + (Fm ϑ).2 (qs j : ZMod (Fm ϑ).1) *
      (((qs j : ℕ) : ℂ) ^ ((ω : ℂ) * Complex.I))) / 2‖)

noncomputable def reg_g4 (T h η M : ℝ) : ℝ → ℝ :=
  (Set.Icc (-T) T).indicator (fun _ => h / 2 * Real.exp (-((1 - 2 * η) * M)))

noncomputable def reg_g5 (T : ℝ) (Φ : ℝ → ℝ) : ℝ → ℝ :=
  {ω : ℝ | T < |ω|}.indicator (fun ω => |Φ ω|)

theorem reg_g2_nonneg {L' : ℕ} (ϑ : DirichletCharacter ℂ L') (h ℓ : ℝ) (hh : 0 < h) (hℓ : 0 < ℓ) (ω : ℝ) :
    0 ≤ reg_g2 ϑ h ℓ ω := by
  unfold reg_g2
  split_ifs
  · exact Set.indicator_nonneg (fun _ _ => by positivity) _
  · exact le_refl _

theorem reg_g3_nonneg {L' : ℕ} (P : Finset ℕ) {k : ℕ} (qs : Fin k → ℕ) (T η h : ℝ)
    (Fm : DirichletCharacter ℂ L' → (Σ f : ℕ, DirichletCharacter ℂ f))
    (ϑ : DirichletCharacter ℂ L') (hh : 0 < h) (ω : ℝ) : 0 ≤ reg_g3 P qs T η h Fm ϑ ω := by
  unfold reg_g3
  exact Set.indicator_nonneg (fun _ _ => by positivity) _

theorem reg_g4_nonneg (T h η M : ℝ) (hh : 0 < h) (ω : ℝ) : 0 ≤ reg_g4 T h η M ω := by
  unfold reg_g4
  exact Set.indicator_nonneg (fun _ _ => by positivity) _

theorem reg_g5_nonneg (T : ℝ) (Φ : ℝ → ℝ) (ω : ℝ) : 0 ≤ reg_g5 T Φ ω := by
  unfold reg_g5
  exact Set.indicator_nonneg (fun _ _ => abs_nonneg _) _

theorem reg_pointwise (L' : ℕ) [NeZero L'] (P P' : Finset ℕ) {k : ℕ} (qs : Fin k → ℕ)
    (X ℓ h ρ T η M D : ℝ) (Φ : ℝ → ℝ)
    (Fm : DirichletCharacter ℂ L' → (Σ f : ℕ, DirichletCharacter ℂ f))
    (hX : 16 ≤ X) (hℓ : 1 ≤ ℓ)
    (hP' : ∀ p ∈ P', p.Prime ∧ X / 2 < p ∧ (p : ℝ) ≤ X ∧ Nat.Coprime p L')
    (hP : ∀ p ∈ P, 0 < p)
    (hPP : P' ⊆ P) (hcard : P.card ≤ P'.card + k)
    (hqs : ∀ j, (qs j).Prime ∧ Nat.Coprime (qs j) L')
    (hρ0 : 0 < ρ) (hρ : ρ ≤ η / 4) (hη0 : 0 < η) (hη3 : η ≤ 1 / 3)
    (hh0 : 0 < h) (hΦb : ∀ ω, |Φ ω| ≤ h / 2)
    (hFm : ∀ ϑ, IsPrimCond D (Fm ϑ) ∧ (ϑ ≠ 1 → (Fm ϑ).1 ≠ 1) ∧
        ∀ n : ℕ, n.Coprime L' → ϑ (n : ZMod L') = (Fm ϑ).2 (n : ZMod (Fm ϑ).1))
    (hM : M = ρ * P'.card) (hM0 : 0 < M)
    (hSp : ∀ ω : ℝ, ω ≠ 0 → |ω| ≤ 40 →
        1 / (2 * (384 * Real.pi) ^ 2) * P'.card * ω ^ 2 / (X / (P'.card * Real.log X)) ^ 2 ≤
          ∑ p ∈ P', distNearestInt (ω * Real.log p / (2 * Real.pi)) ^ 2)
    (hH2 : Real.log (200 * ℓ) ≤
        1 / (2 * (384 * Real.pi) ^ 2) * M / (25 * ((X / (P'.card * Real.log X)) * Real.log X) ^ 2))
    (hk : 5 * (k : ℝ) ≤ η * P'.card)
    (ϑ : DirichletCharacter ℂ L') (ω : ℝ)
    (hω : ¬ (ϑ = 1 ∧ |ω| ≤ 1 / (10 * Real.log X))) :
    ‖Gint P' qs ρ ℓ h Φ ϑ ω‖ ≤ reg_g2 ϑ h ℓ ω + reg_g3 P qs T η h Fm ϑ ω + reg_g4 T h η M ω +
      reg_g5 T Φ ω := by
  classical
  have hρ1 : ρ ≤ 1 := by linarith
  have hρ12 : ρ ≤ 1 / 2 := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hX0 : 0 < X := by linarith
  have hΛ : 0 < Real.log X := Real.log_pos (by linarith)
  have hN' : 0 < (P'.card : ℝ) := by
    by_contra hc
    push_neg at hc
    have := mul_nonpos_of_nonneg_of_nonpos hρ0.le hc
    linarith
  rw [reg_Gint_norm]
  have hF1 := fb_norm_le_one P' qs ρ hρ0.le hρ1 ϑ ω
  have hΦ := hΦb ω
  have hΦ0 := abs_nonneg (Φ ω)
  have n2 := reg_g2_nonneg ϑ h ℓ hh0 hℓ0 ω
  have n3 := reg_g3_nonneg P qs T η h Fm ϑ hh0 ω
  have n4 := reg_g4_nonneg T h η M hh0 ω
  have n5 := reg_g5_nonneg T Φ ω
  by_cases hT : T < |ω|
  · have e5 : reg_g5 T Φ ω = |Φ ω| := by
      unfold reg_g5
      rw [Set.indicator_of_mem (by exact hT)]
    have : |Φ ω| * ‖Fth P' qs ρ ϑ ω‖ ≤ |Φ ω| := by
      calc |Φ ω| * ‖Fth P' qs ρ ϑ ω‖ ≤ |Φ ω| * 1 := by gcongr
        _ = |Φ ω| := mul_one _
    linarith
  · push_neg at hT
    by_cases hc : ϑ = 1 ∧ |ω| < 40
    · obtain ⟨hϑ, h40⟩ := hc
      have hωs : 1 / (10 * Real.log X) < |ω| := by
        by_contra hh
        push_neg at hh
        exact hω ⟨hϑ, hh⟩
      have hωpos : 0 < 1 / (10 * Real.log X) := by positivity
      have hω0 : ω ≠ 0 := by
        intro h0
        rw [h0, abs_zero] at hωs
        linarith
      have hFb := fb_trivial P' qs ρ hρ0.le hρ1
        (fun p hp => ⟨(hP' p hp).1, (hP' p hp).2.2.2⟩) ω
      rw [hM] at hH2
      have hR : 0 < X / (P'.card * Real.log X) := by positivity
      have hexp := reg_num2 ρ P'.card (1 / (2 * (384 * Real.pi) ^ 2)) (X / (P'.card * Real.log X))
        (Real.log X) ℓ ω _ hρ0 hρ12 hN' (by positivity) hR hΛ hℓ0 hωs.le
        (hSp ω hω0 h40.le) hH2
      subst hϑ
      have hF2 : ‖Fth P' qs ρ (1 : DirichletCharacter ℂ L') ω‖ ≤ 1 / (200 * ℓ) := hFb.trans hexp
      have e2 : reg_g2 (1 : DirichletCharacter ℂ L') h ℓ ω = h / 2 * (1 / (200 * ℓ)) := by
        unfold reg_g2
        rw [if_pos rfl, Set.indicator_of_mem]
        rw [Set.mem_Icc]
        constructor <;> linarith [abs_lt.1 h40]
      have : |Φ ω| * ‖Fth P' qs ρ (1 : DirichletCharacter ℂ L') ω‖ ≤ h / 2 * (1 / (200 * ℓ)) :=
        mul_le_mul hΦ hF2 (norm_nonneg _) (by positivity)
      linarith
    · have hcond : ϑ ≠ 1 ∨ 40 ≤ |ω| := by
        by_cases h1 : ϑ = 1
        · right
          by_contra h2
          push_neg at h2
          exact hc ⟨h1, h2⟩
        · left
          exact h1
      by_cases hex : η * P.card ≤ ‖cellSum P (Fm ϑ) ω‖
      · have hmem : ω ∈ exceptionalSet' P T η (Fm ϑ) := by
          have hE : ω ∈ exceptionalSet P T η (Fm ϑ) := ⟨hT, hex⟩
          unfold exceptionalSet'
          split_ifs with h1
          · refine ⟨hE, ?_⟩
            have : ϑ = 1 := by
              by_contra hne
              exact (hFm ϑ).2.1 hne h1
            rcases hcond with h | h
            · exact absurd this h
            · exact h
          · exact hE
        have hq := fb_q P' qs ρ hρ0.le hρ1 ϑ ω
        have hprod : ∏ j, ‖(1 + ϑ (qs j : ZMod L') * (((qs j : ℕ) : ℂ) ^ ((ω : ℂ) * Complex.I))) / 2‖ =
            ∏ j, ‖(1 + (Fm ϑ).2 (qs j : ZMod (Fm ϑ).1) *
              (((qs j : ℕ) : ℂ) ^ ((ω : ℂ) * Complex.I))) / 2‖ := by
          apply Finset.prod_congr rfl
          intro j _
          rw [(hFm ϑ).2.2 (qs j) (hqs j).2]
        have e3 : reg_g3 P qs T η h Fm ϑ ω = h / 2 * ∏ j, ‖(1 + (Fm ϑ).2 (qs j : ZMod (Fm ϑ).1) *
              (((qs j : ℕ) : ℂ) ^ ((ω : ℂ) * Complex.I))) / 2‖ := by
          unfold reg_g3
          rw [Set.indicator_of_mem hmem]
        have : |Φ ω| * ‖Fth P' qs ρ ϑ ω‖ ≤ h / 2 * ∏ j, ‖(1 + (Fm ϑ).2 (qs j : ZMod (Fm ϑ).1) *
              (((qs j : ℕ) : ℂ) ^ ((ω : ℂ) * Complex.I))) / 2‖ :=
          mul_le_mul hΦ (hq.trans hprod.le) (norm_nonneg _) (by positivity)
        linarith
      · push_neg at hex
        have hχ : ∀ p ∈ P', ϑ (p : ZMod L') = (Fm ϑ).2 (p : ZMod (Fm ϑ).1) :=
          fun p hp => (hFm ϑ).2.2 p (hP' p hp).2.2.2
        have hcell := reg_cell P P' k hPP hcard hP η ω ϑ (Fm ϑ) hχ hex
        have hnt := fb_nontrivial P' qs ρ hρ0.le hρ1 ϑ ω
        have hNk : (P.card : ℝ) ≤ P'.card + k := by exact_mod_cast hcard
        have h4 := reg_num4 ρ η P'.card P.card k hρ0 hρ hη0 hη3 hNk (Nat.cast_nonneg _) hk
        have hρρ : 0 ≤ ρ * (1 - ρ) := mul_nonneg hρ0.le (by linarith)
        have h5 : (1 - 2 * η) * M ≤ ρ * (1 - ρ) * ∑ p ∈ P',
            (1 - (ϑ (p : ZMod L') * ((p : ℂ) ^ ((ω : ℂ) * Complex.I))).re) := by
          rw [hM]
          refine h4.trans ?_
          exact mul_le_mul_of_nonneg_left hcell hρρ
        have hF2 : ‖Fth P' qs ρ ϑ ω‖ ≤ Real.exp (-((1 - 2 * η) * M)) :=
          hnt.trans (Real.exp_le_exp.2 (by linarith))
        have e4 : reg_g4 T h η M ω = h / 2 * Real.exp (-((1 - 2 * η) * M)) := by
          unfold reg_g4
          rw [Set.indicator_of_mem]
          rw [Set.mem_Icc]
          constructor <;> linarith [abs_le.1 hT]
        have : |Φ ω| * ‖Fth P' qs ρ ϑ ω‖ ≤ h / 2 * Real.exp (-((1 - 2 * η) * M)) :=
          mul_le_mul hΦ hF2 (norm_nonneg _) (by positivity)
        linarith

end CarmichaelShort.T11

namespace CarmichaelShort.T11

theorem reg_int_Icc_const (a b e : ℝ) (hab : a ≤ b) :
    ∫ ω : ℝ, (Set.Icc a b).indicator (fun _ => e) ω = (b - a) * e := by
  rw [MeasureTheory.integral_indicator_const e measurableSet_Icc]
  simp [MeasureTheory.Measure.real, Real.volume_Icc, hab]

theorem reg_integrable_Icc_const (a b e : ℝ) :
    MeasureTheory.Integrable ((Set.Icc a b).indicator (fun _ => e)) := by
  rw [MeasureTheory.integrable_indicator_iff measurableSet_Icc]
  exact MeasureTheory.integrableOn_const (by simp)

theorem reg_norm_int_le {f : ℝ → ℂ} {g : ℝ → ℝ} {R : Set ℝ} (hR : MeasurableSet R)
    (hg : MeasureTheory.Integrable g) (hg0 : ∀ ω, 0 ≤ g ω) (hfg : ∀ ω ∈ R, ‖f ω‖ ≤ g ω) :
    ‖∫ ω in R, f ω‖ ≤ ∫ ω, g ω := by
  have h1 : ‖∫ ω in R, f ω‖ ≤ ∫ ω in R, g ω :=
    MeasureTheory.norm_integral_le_of_norm_le hg.integrableOn
      ((MeasureTheory.ae_restrict_iff' hR).2 (Filter.Eventually.of_forall hfg))
  exact h1.trans (MeasureTheory.setIntegral_le_integral hg (Filter.Eventually.of_forall hg0))

theorem reg_exc_sub (P : Finset ℕ) (T η : ℝ) (χ : Σ f : ℕ, DirichletCharacter ℂ f) :
    exceptionalSet' P T η χ ⊆ Set.Icc (-T) T := by
  intro ω hω
  have hE : ∀ ω, ω ∈ exceptionalSet P T η χ → ω ∈ Set.Icc (-T) T := by
    intro ω hω
    exact abs_le.1 hω.1
  unfold exceptionalSet' at hω
  split_ifs at hω
  · exact hE ω hω.1
  · exact hE ω hω

theorem reg_g3_int {L' : ℕ} (P : Finset ℕ) {k : ℕ} (qs : Fin k → ℕ) (T η h : ℝ)
    (Fm : DirichletCharacter ℂ L' → (Σ f : ℕ, DirichletCharacter ℂ f))
    (ϑ : DirichletCharacter ℂ L') (hP : ∀ p ∈ P, 0 < p) (hq : ∀ j, 0 < qs j) :
    MeasureTheory.Integrable (reg_g3 P qs T η h Fm ϑ) := by
  unfold reg_g3
  have hmeas := reg_exc_meas P T η (Fm ϑ) hP
  rw [MeasureTheory.integrable_indicator_iff hmeas]
  have hc : Continuous fun ω : ℝ => h / 2 * ∏ j, ‖(1 + (Fm ϑ).2 (qs j : ZMod (Fm ϑ).1) *
      (((qs j : ℕ) : ℂ) ^ ((ω : ℂ) * Complex.I))) / 2‖ := by
    apply continuous_const.mul
    apply continuous_finset_prod
    intro j _
    exact ((continuous_const.add (continuous_const.mul (reg_cpow_cont _ (hq j)))).div_const _).norm
  exact (hc.integrableOn_Icc (a := -T) (b := T)).mono_set (reg_exc_sub P T η (Fm ϑ))

theorem reg_int_sum {a b c d : ℝ → ℝ} (ha : MeasureTheory.Integrable a) (hb : MeasureTheory.Integrable b)
    (hc : MeasureTheory.Integrable c) (hd : MeasureTheory.Integrable d) :
    ∫ ω, (a ω + b ω + c ω + d ω) = (∫ ω, a ω) + (∫ ω, b ω) + (∫ ω, c ω) + ∫ ω, d ω := by
  have h1 : MeasureTheory.Integrable (fun ω => a ω + b ω) := ha.add hb
  have h2 : MeasureTheory.Integrable (fun ω => a ω + b ω + c ω) := h1.add hc
  rw [MeasureTheory.integral_add h2 hd, MeasureTheory.integral_add h1 hc, MeasureTheory.integral_add ha hb]

theorem reg_const (h ℓ : ℝ) (hh : 0 < h) (hℓ : 0 < ℓ) :
    1 / (2 * Real.pi) * (h / 2 * (1 / (200 * ℓ)) * 80 + h / 2 * (1 / (2 * ℓ)) + h / 2 * (1 / (2 * ℓ)) +
      h / (10 ^ 3 * ℓ)) ≤ 1 / 6 * (h / ℓ) := by
  have e : h / 2 * (1 / (200 * ℓ)) * 80 + h / 2 * (1 / (2 * ℓ)) + h / 2 * (1 / (2 * ℓ)) +
      h / (10 ^ 3 * ℓ) = 0.701 * (h / ℓ) := by
    field_simp
    norm_num
  rw [e]
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hhl : 0 ≤ h / ℓ := by positivity
  have h6 : 1 / (2 * Real.pi) ≤ 1 / 6 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h7 : 0 ≤ 0.701 * (h / ℓ) := by positivity
  calc 1 / (2 * Real.pi) * (0.701 * (h / ℓ)) ≤ 1 / 6 * (0.701 * (h / ℓ)) :=
        mul_le_mul_of_nonneg_right h6 h7
    _ ≤ 1 / 6 * (h / ℓ) := by nlinarith

theorem reg_final (h ℓ a b s B : ℝ) (hh : 0 < h) (hℓ : 0 < ℓ)
    (hR1 : h / 2 * (1 / ℓ) * (9 / 10) ≤ a) (hneg : -s ≤ b) (hs : s ≤ B) (hB : B ≤ 1 / 6 * (h / ℓ)) :
    h / (4 * ℓ) ≤ a + b := by
  have hhl : 0 ≤ h / ℓ := by positivity
  have e1 : h / 2 * (1 / ℓ) * (9 / 10) = 0.45 * (h / ℓ) := by field_simp; norm_num
  have e2 : h / (4 * ℓ) = 0.25 * (h / ℓ) := by field_simp; norm_num
  rw [e2]
  rw [e1] at hR1
  linarith

end CarmichaelShort.T11

namespace CarmichaelShort.T11

set_option maxHeartbeats 4000000 in
theorem regions (L' : ℕ) [NeZero L'] (P P' : Finset ℕ) {k : ℕ} (qs : Fin k → ℕ)
    (X ℓ h ρ T D η J C4 Kc V M : ℝ) (Φ : ℝ → ℝ)
    (Fm : DirichletCharacter ℂ L' → (Σ f : ℕ, DirichletCharacter ℂ f))
    (hX : 16 ≤ X) (hℓ : 1 ≤ ℓ)
    (hP' : ∀ p ∈ P', p.Prime ∧ X / 2 < p ∧ (p : ℝ) ≤ X ∧ Nat.Coprime p L')
    (hP : ∀ p ∈ P, 0 < p)
    (hPP : P' ⊆ P) (hcard : P.card ≤ P'.card + k)
    (hqs : ∀ j, (qs j).Prime ∧ Nat.Coprime (qs j) L')
    (hρ0 : 0 < ρ) (hρ : ρ ≤ η / 4) (hη0 : 0 < η) (hη3 : η ≤ 1 / 3)
    (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hΦi : MeasureTheory.Integrable Φ) (hΦc : Continuous Φ) (hΦb : ∀ ω, |Φ ω| ≤ h / 2)
    (hD1 : 1 ≤ D) (hH : (Fintype.card (DirichletCharacter ℂ L') : ℝ) ≤ D)
    (hT0 : 0 < T) (hJ : 4 ≤ J) (heJ : Real.exp J = 10 ^ 6 * D * ℓ / h)
    (hTail : ∫ ω in {ω : ℝ | T < |ω|}, |Φ ω| ≤ 10 ^ 3 * (J + 1) ^ 2 * Real.exp (-(2 * J)))
    (hFm : ∀ ϑ, IsPrimCond D (Fm ϑ) ∧ (ϑ ≠ 1 → (Fm ϑ).1 ≠ 1) ∧
        ∀ n : ℕ, n.Coprime L' → ϑ (n : ZMod L') = (Fm ϑ).2 (n : ZMod (Fm ϑ).1))
    (hM : M = ρ * P'.card) (hM0 : 0 < M)
    (hV : 1 / 4 * M * Real.log X ^ 2 ≤ V ∧ V ≤ 2 * M * Real.log X ^ 2)
    (hVℓ : 4 * Real.pi * M * Real.log X ^ 2 ≤ ℓ ^ 2)
    (hLL : h / 2 * (2 * Real.pi * V) ^ (-(1 / 2 : ℝ)) * (1 - C4 * M ^ (-(1 / 8 : ℝ))) ≤
        (((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ ω in Set.Icc (-(1 / (10 * Real.log X))) (1 / (10 * Real.log X)),
            Gint P' qs ρ ℓ h Φ (1 : DirichletCharacter ℂ L') ω).re)
    (hC4 : C4 * M ^ (-(1 / 8 : ℝ)) ≤ 1 / 10)
    (hSp : ∀ ω : ℝ, ω ≠ 0 → |ω| ≤ 40 →
        1 / (2 * (384 * Real.pi) ^ 2) * P'.card * ω ^ 2 / (X / (P'.card * Real.log X)) ^ 2 ≤
          ∑ p ∈ P', distNearestInt (ω * Real.log p / (2 * Real.pi)) ^ 2)
    (hH2 : Real.log (200 * ℓ) ≤
        1 / (2 * (384 * Real.pi) ^ 2) * M / (25 * ((X / (P'.card * Real.log X)) * Real.log X) ^ 2))
    (hCorr : ∑ ϑ : DirichletCharacter ℂ L', ∫ ω in exceptionalSet' P T η (Fm ϑ),
        ∏ j, ‖(1 + (Fm ϑ).2 (qs j : ZMod (Fm ϑ).1) * (((qs j : ℕ) : ℂ) ^ ((ω : ℂ) * Complex.I))) / 2‖
          ≤ 9 / 2 * Kc * (0.77 : ℝ) ^ k)
    (hK3 : 9 / 2 * Kc * (0.77 : ℝ) ^ k * ℓ ≤ 1 / 2)
    (h4 : 4 * T * D * ℓ ≤ Real.exp ((1 - 2 * η) * M))
    (hk : 5 * (k : ℝ) ≤ η * P'.card) :
    h / (4 * (Fintype.card (DirichletCharacter ℂ L') : ℝ) * ℓ) ≤
      ((1 / (Fintype.card (DirichletCharacter ℂ L') : ℂ)) *
        ∑ ϑ : DirichletCharacter ℂ L',
          (((1 / (2 * Real.pi) : ℝ)) : ℂ) * ∫ ω : ℝ, Gint P' qs ρ ℓ h Φ ϑ ω).re := by
  classical
  have hρ1 : ρ ≤ 1 := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hD0 : 0 < D := by linarith
  have hΛ : 0 < Real.log X := Real.log_pos (by linarith)
  have hP'pos : ∀ p ∈ P', 0 < p := fun p hp => (hP' p hp).1.pos
  have hqpos : ∀ j, 0 < qs j := fun j => (hqs j).1.pos
  have hmpos : 0 < Fintype.card (DirichletCharacter ℂ L') := Fintype.card_pos
  have hmR : (0 : ℝ) < (Fintype.card (DirichletCharacter ℂ L') : ℝ) := by exact_mod_cast hmpos
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = (Fintype.card (DirichletCharacter ℂ L') : ℝ) := ⟨_, rfl⟩
  rw [← hmdef] at hH hmR
  have hre : (1 / (Fintype.card (DirichletCharacter ℂ L') : ℂ)) = (((1 / m : ℝ)) : ℂ) := by
    rw [hmdef]; simp
  rw [hre, ← hmdef]
  obtain ⟨ωs, hωs⟩ : ∃ ωs : ℝ, ωs = 1 / (10 * Real.log X) := ⟨_, rfl⟩
  have hωs0 : 0 < ωs := by rw [hωs]; positivity
  rw [← hωs] at hLL
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = (((1 / (2 * Real.pi) : ℝ)) : ℂ) := ⟨_, rfl⟩
  rw [← hc] at hLL ⊢
  have hpi : 3 < Real.pi := Real.pi_gt_three
  -- decomposition
  obtain ⟨Sx, hSxdef⟩ : ∃ Sx : DirichletCharacter ℂ L' → Set ℝ,
      Sx = fun ϑ => if ϑ = 1 then Set.Icc (-ωs) ωs else ∅ := ⟨_, rfl⟩
  have hSx : ∀ ϑ, MeasurableSet (Sx ϑ) := by
    intro ϑ
    rw [hSxdef]
    dsimp only
    split_ifs
    · exact measurableSet_Icc
    · exact MeasurableSet.empty
  have hint : ∀ ϑ : DirichletCharacter ℂ L', MeasureTheory.Integrable fun ω : ℝ => Gint P' qs ρ ℓ h Φ ϑ ω :=
    fun ϑ => reg_Gint_int P' qs ρ ℓ h Φ hΦc hΦi hρ0.le hρ1 hP'pos hqpos ϑ
  have hdecomp : ∀ ϑ : DirichletCharacter ℂ L', ∫ ω, Gint P' qs ρ ℓ h Φ ϑ ω =
      (if ϑ = 1 then ∫ ω in Set.Icc (-ωs) ωs, Gint P' qs ρ ℓ h Φ (1 : DirichletCharacter ℂ L') ω else 0) +
        ∫ ω in (Sx ϑ)ᶜ, Gint P' qs ρ ℓ h Φ ϑ ω := by
    intro ϑ
    rw [← MeasureTheory.integral_add_compl (hSx ϑ) (hint ϑ)]
    by_cases h1 : ϑ = 1
    · subst h1
      simp [hSxdef]
    · simp [hSxdef, h1]
  have hA : ∑ ϑ : DirichletCharacter ℂ L', c * ∫ ω, Gint P' qs ρ ℓ h Φ ϑ ω =
      c * (∫ ω in Set.Icc (-ωs) ωs, Gint P' qs ρ ℓ h Φ (1 : DirichletCharacter ℂ L') ω) +
        ∑ ϑ : DirichletCharacter ℂ L', c * ∫ ω in (Sx ϑ)ᶜ, Gint P' qs ρ ℓ h Φ ϑ ω := by
    have : ∀ ϑ : DirichletCharacter ℂ L', c * ∫ ω, Gint P' qs ρ ℓ h Φ ϑ ω =
        (if ϑ = 1 then c * ∫ ω in Set.Icc (-ωs) ωs, Gint P' qs ρ ℓ h Φ (1 : DirichletCharacter ℂ L') ω else 0) +
          c * ∫ ω in (Sx ϑ)ᶜ, Gint P' qs ρ ℓ h Φ ϑ ω := by
      intro ϑ
      rw [hdecomp ϑ, mul_add, mul_ite, mul_zero]
    have h2 : ∑ ϑ : DirichletCharacter ℂ L', (if ϑ = 1 then c * ∫ ω in Set.Icc (-ωs) ωs,
        Gint P' qs ρ ℓ h Φ (1 : DirichletCharacter ℂ L') ω else 0) =
        c * ∫ ω in Set.Icc (-ωs) ωs, Gint P' qs ρ ℓ h Φ (1 : DirichletCharacter ℂ L') ω := by
      simp
    rw [Finset.sum_congr rfl (fun ϑ _ => this ϑ), Finset.sum_add_distrib, h2]
  -- pointwise bound and integrals
  have hI2 : ∀ ϑ : DirichletCharacter ℂ L', MeasureTheory.Integrable (reg_g2 ϑ h ℓ) := by
    intro ϑ
    unfold reg_g2
    by_cases h1 : ϑ = 1
    · simp only [h1, if_true]
      exact reg_integrable_Icc_const _ _ _
    · simp only [h1, if_false]
      exact MeasureTheory.integrable_zero _ _ _
  have hI3 := fun ϑ => reg_g3_int P qs T η h Fm ϑ hP hqpos
  have hI4 : MeasureTheory.Integrable (reg_g4 T h η M) := reg_integrable_Icc_const _ _ _
  have hI5 : MeasureTheory.Integrable (reg_g5 T Φ) := by
    unfold reg_g5
    exact hΦi.abs.indicator (measurableSet_lt measurable_const measurable_id.abs)
  have hgI : ∀ ϑ : DirichletCharacter ℂ L', MeasureTheory.Integrable (fun ω =>
      reg_g2 ϑ h ℓ ω + reg_g3 P qs T η h Fm ϑ ω + reg_g4 T h η M ω + reg_g5 T Φ ω) :=
    fun ϑ => (((hI2 ϑ).add (hI3 ϑ)).add hI4).add hI5
  have hg0 : ∀ (ϑ : DirichletCharacter ℂ L') (ω : ℝ),
      0 ≤ reg_g2 ϑ h ℓ ω + reg_g3 P qs T η h Fm ϑ ω + reg_g4 T h η M ω + reg_g5 T Φ ω := by
    intro ϑ ω
    have := reg_g2_nonneg ϑ h ℓ hh0 hℓ0 ω
    have := reg_g3_nonneg P qs T η h Fm ϑ hh0 ω
    have := reg_g4_nonneg T h η M hh0 ω
    have := reg_g5_nonneg T Φ ω
    linarith
  have hbound : ∀ ϑ : DirichletCharacter ℂ L', ‖c * ∫ ω in (Sx ϑ)ᶜ, Gint P' qs ρ ℓ h Φ ϑ ω‖ ≤
      1 / (2 * Real.pi) * ((∫ ω, reg_g2 ϑ h ℓ ω) + (∫ ω, reg_g3 P qs T η h Fm ϑ ω) +
        (∫ ω, reg_g4 T h η M ω) + ∫ ω, reg_g5 T Φ ω) := by
    intro ϑ
    rw [norm_mul, hc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have := reg_norm_int_le (f := fun ω => Gint P' qs ρ ℓ h Φ ϑ ω)
      (g := fun ω => reg_g2 ϑ h ℓ ω + reg_g3 P qs T η h Fm ϑ ω + reg_g4 T h η M ω + reg_g5 T Φ ω)
      (hSx ϑ).compl (hgI ϑ) (hg0 ϑ) (by
      intro ω hω
      have hω' : ¬ (ϑ = 1 ∧ |ω| ≤ 1 / (10 * Real.log X)) := by
        rintro ⟨h1, h2⟩
        apply hω
        rw [hSxdef]
        simp only [h1, if_true]
        rw [← hωs] at h2
        exact Set.mem_Icc.2 (abs_le.1 h2)
      exact reg_pointwise L' P P' qs X ℓ h ρ T η M D Φ Fm hX hℓ hP' hP hPP hcard hqs hρ0 hρ hη0 hη3
        hh0 hΦb hFm hM hM0 hSp hH2 hk ϑ ω hω')
    refine this.trans (le_of_eq ?_)
    exact reg_int_sum (hI2 ϑ) (hI3 ϑ) hI4 hI5
  -- the sums
  have s2 : ∑ ϑ : DirichletCharacter ℂ L', ∫ ω, reg_g2 ϑ h ℓ ω = h / 2 * (1 / (200 * ℓ)) * 80 := by
    have : ∀ ϑ : DirichletCharacter ℂ L', ∫ ω, reg_g2 ϑ h ℓ ω =
        if ϑ = 1 then h / 2 * (1 / (200 * ℓ)) * 80 else 0 := by
      intro ϑ
      unfold reg_g2
      by_cases h1 : ϑ = 1
      · simp only [h1, if_true]
        rw [reg_int_Icc_const _ _ _ (by norm_num)]
        ring
      · simp [h1]
    rw [Finset.sum_congr rfl (fun ϑ _ => this ϑ)]
    simp
  have s3 : ∑ ϑ : DirichletCharacter ℂ L', ∫ ω, reg_g3 P qs T η h Fm ϑ ω ≤
      h / 2 * (9 / 2 * Kc * (0.77 : ℝ) ^ k) := by
    have : ∀ ϑ : DirichletCharacter ℂ L', ∫ ω, reg_g3 P qs T η h Fm ϑ ω =
        h / 2 * ∫ ω in exceptionalSet' P T η (Fm ϑ),
          ∏ j, ‖(1 + (Fm ϑ).2 (qs j : ZMod (Fm ϑ).1) * (((qs j : ℕ) : ℂ) ^ ((ω : ℂ) * Complex.I))) / 2‖ := by
      intro ϑ
      unfold reg_g3
      rw [MeasureTheory.integral_indicator (reg_exc_meas P T η (Fm ϑ) hP),
        MeasureTheory.integral_const_mul]
    rw [Finset.sum_congr rfl (fun ϑ _ => this ϑ), ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hCorr (by positivity)
  have e4 : Real.exp (-((1 - 2 * η) * M)) ≤ 1 / (4 * T * D * ℓ) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by positivity) h4
  have s4 : ∑ ϑ : DirichletCharacter ℂ L', ∫ ω, reg_g4 T h η M ω ≤ h / 2 * (1 / (2 * ℓ)) := by
    have : ∀ ϑ : DirichletCharacter ℂ L', ∫ ω, reg_g4 T h η M ω =
        (T - -T) * (h / 2 * Real.exp (-((1 - 2 * η) * M))) := by
      intro ϑ
      unfold reg_g4
      exact reg_int_Icc_const _ _ _ (by linarith)
    rw [Finset.sum_congr rfl (fun ϑ _ => this ϑ), Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← hmdef]
    have h1 : (T - -T) * (h / 2 * Real.exp (-((1 - 2 * η) * M))) ≤
        (T - -T) * (h / 2 * (1 / (4 * T * D * ℓ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e4 (by positivity)) (by linarith)
    calc m * ((T - -T) * (h / 2 * Real.exp (-((1 - 2 * η) * M))))
        ≤ D * ((T - -T) * (h / 2 * (1 / (4 * T * D * ℓ)))) := by
          apply mul_le_mul hH h1 (mul_nonneg (by linarith) (by positivity)) (by linarith)
      _ = h / 2 * (1 / (2 * ℓ)) := by
          have : D ≠ 0 := hD0.ne'
          have : T ≠ 0 := hT0.ne'
          field_simp
          ring
  have s5 : ∑ ϑ : DirichletCharacter ℂ L', ∫ ω, reg_g5 T Φ ω ≤ h / (10 ^ 3 * ℓ) := by
    have : ∀ ϑ : DirichletCharacter ℂ L', ∫ ω, reg_g5 T Φ ω = ∫ ω in {ω : ℝ | T < |ω|}, |Φ ω| := by
      intro ϑ
      unfold reg_g5
      exact MeasureTheory.integral_indicator (measurableSet_lt measurable_const measurable_id.abs)
    rw [Finset.sum_congr rfl (fun ϑ _ => this ϑ), Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← hmdef]
    exact reg_num5 J D ℓ h m _ hJ heJ hD1 hℓ0 hh0 hmR.le hH hTail
  have hK3' : 9 / 2 * Kc * (0.77 : ℝ) ^ k ≤ 1 / (2 * ℓ) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  -- region 1
  have hVpos : 0 < V := by
    have : 0 < Real.log X ^ 2 := by positivity
    nlinarith [hV.1]
  have hsq : Real.sqrt (2 * Real.pi * V) ≤ ℓ := by
    have h1 : 2 * Real.pi * V ≤ 2 * Real.pi * (2 * M * Real.log X ^ 2) :=
      mul_le_mul_of_nonneg_left hV.2 (by positivity)
    have h2 : 2 * Real.pi * (2 * M * Real.log X ^ 2) = 4 * Real.pi * M * Real.log X ^ 2 := by ring
    calc Real.sqrt (2 * Real.pi * V) ≤ Real.sqrt (ℓ ^ 2) := by
          apply Real.sqrt_le_sqrt
          linarith
      _ = ℓ := Real.sqrt_sq hℓ0.le
  have hrpow : (2 * Real.pi * V) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (2 * Real.pi * V))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_mul (by positivity)]
    norm_num
  have hinv : 1 / ℓ ≤ (2 * Real.pi * V) ^ (-(1 / 2 : ℝ)) := by
    rw [hrpow, one_div]
    exact inv_anti₀ (Real.sqrt_pos.2 (by positivity)) hsq
  have hR1 : h / 2 * (1 / ℓ) * (9 / 10) ≤
      (c * ∫ ω in Set.Icc (-ωs) ωs, Gint P' qs ρ ℓ h Φ (1 : DirichletCharacter ℂ L') ω).re := by
    refine le_trans ?_ hLL
    have h1 : 9 / 10 ≤ 1 - C4 * M ^ (-(1 / 8 : ℝ)) := by linarith
    have h2 : 0 ≤ (2 * Real.pi * V) ^ (-(1 / 2 : ℝ)) := by positivity
    calc h / 2 * (1 / ℓ) * (9 / 10) ≤ h / 2 * (2 * Real.pi * V) ^ (-(1 / 2 : ℝ)) * (9 / 10) := by
          gcongr
      _ ≤ h / 2 * (2 * Real.pi * V) ^ (-(1 / 2 : ℝ)) * (1 - C4 * M ^ (-(1 / 8 : ℝ))) := by
          apply mul_le_mul_of_nonneg_left h1 (by positivity)
  -- assembling
  have hsumB : ∑ ϑ : DirichletCharacter ℂ L', ‖c * ∫ ω in (Sx ϑ)ᶜ, Gint P' qs ρ ℓ h Φ ϑ ω‖ ≤
      1 / (2 * Real.pi) * (h / 2 * (1 / (200 * ℓ)) * 80 + h / 2 * (1 / (2 * ℓ)) + h / 2 * (1 / (2 * ℓ)) +
        h / (10 ^ 3 * ℓ)) := by
    refine (Finset.sum_le_sum (fun ϑ _ => hbound ϑ)).trans ?_
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, s2]
    have h3' : h / 2 * (9 / 2 * Kc * (0.77 : ℝ) ^ k) ≤ h / 2 * (1 / (2 * ℓ)) :=
      mul_le_mul_of_nonneg_left hK3' (by positivity)
    linarith
  have hconst := reg_const h ℓ hh0 hℓ0
  -- real part of the total
  have hReA : h / (4 * ℓ) ≤ (∑ ϑ : DirichletCharacter ℂ L', c * ∫ ω, Gint P' qs ρ ℓ h Φ ϑ ω).re := by
    rw [hA, Complex.add_re, Complex.re_sum]
    have hneg : -(∑ ϑ : DirichletCharacter ℂ L', ‖c * ∫ ω in (Sx ϑ)ᶜ, Gint P' qs ρ ℓ h Φ ϑ ω‖) ≤
        ∑ ϑ : DirichletCharacter ℂ L', (c * ∫ ω in (Sx ϑ)ᶜ, Gint P' qs ρ ℓ h Φ ϑ ω).re := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum
      intro ϑ _
      have := Complex.abs_re_le_norm (c * ∫ ω in (Sx ϑ)ᶜ, Gint P' qs ρ ℓ h Φ ϑ ω)
      linarith [neg_abs_le (c * ∫ ω in (Sx ϑ)ᶜ, Gint P' qs ρ ℓ h Φ ϑ ω).re]
    exact reg_final h ℓ _ _ _ _ hh0 hℓ0 hR1 hneg hsumB hconst
  -- final
  rw [Complex.re_ofReal_mul]
  have : h / (4 * m * ℓ) = 1 / m * (h / (4 * ℓ)) := by field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_left hReA (by positivity)

end CarmichaelShort.T11

theorem solution (L' : ℕ) [NeZero L'] (P P' : Finset ℕ) {k : ℕ} (qs : Fin k → ℕ)
    (X ℓ h ρ T D η J C4 Kc V M : ℝ) (Φ : ℝ → ℝ)
    (Fm : DirichletCharacter ℂ L' → (Σ f : ℕ, DirichletCharacter ℂ f))
    (hX : 16 ≤ X) (hℓ : 1 ≤ ℓ)
    (hP' : ∀ p ∈ P', p.Prime ∧ X / 2 < p ∧ (p : ℝ) ≤ X ∧ Nat.Coprime p L')
    (hP : ∀ p ∈ P, 0 < p)
    (hPP : P' ⊆ P) (hcard : P.card ≤ P'.card + k)
    (hqs : ∀ j, (qs j).Prime ∧ Nat.Coprime (qs j) L')
    (hρ0 : 0 < ρ) (hρ : ρ ≤ η / 4) (hη0 : 0 < η) (hη3 : η ≤ 1 / 3)
    (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hΦi : MeasureTheory.Integrable Φ) (hΦc : Continuous Φ) (hΦb : ∀ ω, |Φ ω| ≤ h / 2)
    (hD1 : 1 ≤ D) (hH : (Fintype.card (DirichletCharacter ℂ L') : ℝ) ≤ D)
    (hT0 : 0 < T) (hJ : 4 ≤ J) (heJ : Real.exp J = 10 ^ 6 * D * ℓ / h)
    (hTail : ∫ ω in {ω : ℝ | T < |ω|}, |Φ ω| ≤ 10 ^ 3 * (J + 1) ^ 2 * Real.exp (-(2 * J)))
    (hFm : ∀ ϑ, IsPrimCond D (Fm ϑ) ∧ (ϑ ≠ 1 → (Fm ϑ).1 ≠ 1) ∧
        ∀ n : ℕ, n.Coprime L' → ϑ (n : ZMod L') = (Fm ϑ).2 (n : ZMod (Fm ϑ).1))
    (hM : M = ρ * P'.card) (hM0 : 0 < M)
    (hV : 1 / 4 * M * Real.log X ^ 2 ≤ V ∧ V ≤ 2 * M * Real.log X ^ 2)
    (hVℓ : 4 * Real.pi * M * Real.log X ^ 2 ≤ ℓ ^ 2)
    (hLL : h / 2 * (2 * Real.pi * V) ^ (-(1 / 2 : ℝ)) * (1 - C4 * M ^ (-(1 / 8 : ℝ))) ≤
        (((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ ω in Set.Icc (-(1 / (10 * Real.log X))) (1 / (10 * Real.log X)),
            T11.Gint P' qs ρ ℓ h Φ (1 : DirichletCharacter ℂ L') ω).re)
    (hC4 : C4 * M ^ (-(1 / 8 : ℝ)) ≤ 1 / 10)
    (hSp : ∀ ω : ℝ, ω ≠ 0 → |ω| ≤ 40 →
        1 / (2 * (384 * Real.pi) ^ 2) * P'.card * ω ^ 2 / (X / (P'.card * Real.log X)) ^ 2 ≤
          ∑ p ∈ P', distNearestInt (ω * Real.log p / (2 * Real.pi)) ^ 2)
    (hH2 : Real.log (200 * ℓ) ≤
        1 / (2 * (384 * Real.pi) ^ 2) * M / (25 * ((X / (P'.card * Real.log X)) * Real.log X) ^ 2))
    (hCorr : ∑ ϑ : DirichletCharacter ℂ L', ∫ ω in exceptionalSet' P T η (Fm ϑ),
        ∏ j, ‖(1 + (Fm ϑ).2 (qs j : ZMod (Fm ϑ).1) * (((qs j : ℕ) : ℂ) ^ ((ω : ℂ) * Complex.I))) / 2‖
          ≤ 9 / 2 * Kc * (0.77 : ℝ) ^ k)
    (hK3 : 9 / 2 * Kc * (0.77 : ℝ) ^ k * ℓ ≤ 1 / 2)
    (h4 : 4 * T * D * ℓ ≤ Real.exp ((1 - 2 * η) * M))
    (hk : 5 * (k : ℝ) ≤ η * P'.card) :
    h / (4 * (Fintype.card (DirichletCharacter ℂ L') : ℝ) * ℓ) ≤
      ((1 / (Fintype.card (DirichletCharacter ℂ L') : ℂ)) *
        ∑ ϑ : DirichletCharacter ℂ L',
          (((1 / (2 * Real.pi) : ℝ)) : ℂ) * ∫ ω : ℝ, T11.Gint P' qs ρ ℓ h Φ ϑ ω).re :=
  T11.regions L' P P' qs X ℓ h ρ T D η J C4 Kc V M Φ Fm hX hℓ hP' hP hPP hcard hqs hρ0 hρ hη0 hη3 hh0 hh1 hΦi hΦc hΦb hD1 hH hT0 hJ heJ hTail hFm hM hM0 hV hVℓ hLL hC4 hSp hH2 hCorr hK3 h4 hk
