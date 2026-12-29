/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `CarmichaelShort.l22_twisted_trivial`, Prove2Me theorem d36ee46c-2249-5faf-af25-2140f7d06aa4
  https://prove2.me/theorems/d36ee46c-2249-5faf-af25-2140f7d06aa4
Submission 1398da70-ce41-41bf-abb3-e437ee3b78de by vincentmele,
  submitted 2026-12-23 06:24 UTC, accepted 2026-12-23 06:26 UTC.
Statement by vincentmele, published 2026-12-23 05:19 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 06:26 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_CarmichaelShort_l22_twisted_trivial`;
  61 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
import Theorems.Thm_Helfgott_twisted_prime_LFunction_mellin
import Theorems.Thm_Zeta23_WeilEF_vertical_line_shift
import Theorems.Thm_MellinPaleyWiener_differentiable_and_forall_decay_and_inversion_of_contDiff_of_hasCompactSupport
import Theorems.Thm_CarmichaelShort_l22_logDeriv_zeta1_bound
set_option autoImplicit false

open Real Filter
open scoped Topology
open CarmichaelShort


/-! Lemma 2.2, step 3a: the non-principal case of the twisted smoothed von Mangoldt sum, by the contour shift. -/

open MeasureTheory Set

/-- `Helfgott.twisted_prime_LFunction_mellin` (ed8e6df2, Proved, public). -/
private def HelfgottStatement : Prop :=
  ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (σ x : ℝ) (hσ : 1 < σ) (hx : 0 < x)
    (f : ℝ → ℂ) (hf : MellinConvergent f (σ : ℂ))
    (hF : Complex.VerticalIntegrable (mellin f) σ)
    (hcont : ContinuousOn f (Ioi (0 : ℝ))),
   Integrable (fun t : ℝ =>
      (x : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) *
      mellin f ((σ : ℂ) + (t : ℂ) * Complex.I) *
      (-deriv χ.LFunction ((σ : ℂ) + (t : ℂ) * Complex.I) /
        χ.LFunction ((σ : ℂ) + (t : ℂ) * Complex.I))) ∧
    HasSum (fun n : ℕ => χ n * (ArithmeticFunction.vonMangoldt n : ℂ) * f ((n : ℝ) / x))
      ((1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ,
        (x : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) *
        mellin f ((σ : ℂ) + (t : ℂ) * Complex.I) *
        (-deriv χ.LFunction ((σ : ℂ) + (t : ℂ) * Complex.I) /
          χ.LFunction ((σ : ℂ) + (t : ℂ) * Complex.I)))

/-- `Zeta23.WeilEF.vertical_line_shift` (9a26234d, Proved, public). -/
private def VLSStatement : Prop :=
  ∀ {f : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → DifferentiableAt ℂ f s)
    {φ : ℝ → ℝ} (hφ : Integrable φ)
    (hbound : ∀ (σ t : ℝ), a ≤ σ → σ ≤ b → ‖f (σ + t * Complex.I)‖ ≤ φ t)
    (hφtop : Filter.Tendsto φ Filter.atTop (nhds 0))
    (hφbot : Filter.Tendsto φ Filter.atBot (nhds 0)),
   ∫ t : ℝ, f (b + t * Complex.I) = ∫ t : ℝ, f (a + t * Complex.I)

/-- `MellinPaleyWiener.differentiable_and_forall_decay_and_inversion_of_contDiff_of_hasCompactSupport` (43389181, Proved, public). -/
private def MPWStatement : Prop :=
  ∀ (h : ℝ → ℂ) (_hh : ContDiff ℝ (⊤ : ℕ∞) h) (_hhc : HasCompactSupport h),
   Differentiable ℂ (fun s : ℂ => ∫ u : ℝ, h u * Complex.exp (s * (u : ℂ))) ∧
    (∀ (n : ℕ) (σ₀ : ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∀ σ' : ℝ, |σ'| ≤ σ₀ → ∀ t : ℝ,
      (1 + |t|) ^ n * ‖∫ u : ℝ, h u * Complex.exp (((σ' : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ))‖ ≤ C) ∧
    (∀ (σ' u : ℝ), h u = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
      ∫ t : ℝ, (∫ v : ℝ, h v * Complex.exp (((σ' : ℂ) + (t : ℂ) * Complex.I) * (v : ℂ))) *
        Complex.exp (-(((σ' : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ))))

/-- Step 2 (proved here: `l22/P187_l22_S2.lean`, `logDeriv_zeta1_bound`), for g(s) = (s − 1)ζ(s) = `riemannZeta₁ s`. -/
private def Zeta1LogDerivStatement : Prop :=
  ∀ (σ t : ℝ), 1 / 2 < σ → σ ≤ 2 →
    ‖logDeriv riemannZeta₁ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      12 * Real.log (9 * (4 + |t|) ^ 2) / (σ - 1 / 2) ^ 2

namespace S3

private noncomputable def Mu (u : ℝ → ℝ) (s : ℂ) : ℂ :=
  ∫ w : ℝ, ((u (Real.exp w) : ℝ) : ℂ) * Complex.exp (s * (w : ℂ))

private noncomputable def fT (u : ℝ → ℝ) (Δ : ℝ) : ℝ → ℂ :=
  fun v => ((u v : ℝ) : ℂ) * (v : ℂ) ^ ((Δ : ℂ) * Complex.I)

private lemma mellin_u_eq (u : ℝ → ℝ) (s : ℂ) :
    mellin (fun v : ℝ => ((u v : ℝ) : ℂ)) s = Mu u s := by
  unfold mellin Mu
  have h := integral_image_eq_integral_abs_deriv_smul (s := (Set.univ : Set ℝ)) (f := Real.exp)
    (f' := Real.exp) MeasurableSet.univ (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
    Real.exp_injective.injOn (fun y : ℝ => (y : ℂ) ^ (s - 1) • ((u y : ℝ) : ℂ))
  rw [Set.image_univ, Real.range_exp] at h
  rw [h, Measure.restrict_univ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have key : (((Real.exp x : ℝ)) : ℂ) ^ (s - 1) = Complex.exp (x * (s - 1)) := by
    rw [Complex.cpow_def_of_ne_zero (by simp), Complex.ofReal_exp,
      Complex.log_exp (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le])]
  have e2 : Complex.exp (x : ℂ) * Complex.exp ((x : ℂ) * (s - 1)) = Complex.exp (s * x) := by
    rw [← Complex.exp_add]; congr 1; ring
  simp only [abs_of_pos (Real.exp_pos x), Complex.real_smul, smul_eq_mul]
  rw [key, Complex.ofReal_exp]
  linear_combination ((u (Real.exp x) : ℝ) : ℂ) * e2

private lemma mellin_tw (u : ℝ → ℝ) (Δ : ℝ) (s : ℂ) :
    mellin (fT u Δ) s = Mu u (s + Δ * Complex.I) := by
  rw [← mellin_u_eq]
  unfold mellin
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (show (0:ℝ) < t from ht))
  simp only [fT, smul_eq_mul]
  rw [show s + Δ * Complex.I - 1 = (s - 1) + Δ * Complex.I by ring, Complex.cpow_add _ _ ht']
  ring

private lemma mellin_fT_line (u : ℝ → ℝ) (Δ σ t : ℝ) :
    mellin (fT u Δ) ((σ : ℂ) + (t : ℂ) * Complex.I) =
      Mu u ((σ : ℂ) + ((t + Δ : ℝ) : ℂ) * Complex.I) := by
  rw [mellin_tw]; congr 1; push_cast; ring

private lemma contDiff_h (u : ℝ → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    ContDiff ℝ (⊤ : ℕ∞) (fun w : ℝ => ((u (Real.exp w) : ℝ) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (hu.comp Real.contDiff_exp)

private lemma hcs_h (u : ℝ → ℝ) (hsupp : HasCompactSupport u) (hpos : tsupport u ⊆ Set.Ioi 0) :
    HasCompactSupport (fun w : ℝ => ((u (Real.exp w) : ℝ) : ℂ)) := by
  refine HasCompactSupport.intro (K := Real.log '' tsupport u) ?_ ?_
  · exact hsupp.isCompact.image_of_continuousOn
      (Real.continuousOn_log.mono fun x hx => (hpos hx).ne')
  · intro w hw
    by_contra hne
    apply hw
    have h1 : u (Real.exp w) ≠ 0 := by intro h; apply hne; simp [h]
    have h2 : Real.exp w ∈ tsupport u := subset_tsupport _ h1
    exact ⟨_, h2, Real.log_exp w⟩

private lemma mu_facts (hMP : MPWStatement) (u : ℝ → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hsupp : HasCompactSupport u) (hpos : tsupport u ⊆ Set.Ioi 0) :
    Differentiable ℂ (Mu u) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ σ' : ℝ, |σ'| ≤ 2 → ∀ t : ℝ,
      ‖Mu u ((σ' : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C / (1 + |t|) ^ 3 := by
  obtain ⟨hd, hdec, -⟩ := hMP _ (contDiff_h u hu) (hcs_h u hsupp hpos)
  refine ⟨hd, ?_⟩
  obtain ⟨C, hC0, hC⟩ := hdec 3 2
  refine ⟨C, hC0, fun σ' hσ t => ?_⟩
  have h := hC σ' hσ t
  rw [le_div_iff₀ (by positivity)]
  rw [mul_comm] at h
  exact h

private lemma integrable_inv_pow (k : ℕ) (hk : 2 ≤ k) :
    Integrable (fun y : ℝ => ((1 + |y|) ^ k)⁻¹) := by
  have hk' : (Module.finrank ℝ ℝ : ℝ) < (k : ℝ) := by
    have : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
    simpa using this
  have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := (k : ℝ)) hk'
  refine h.congr (Filter.Eventually.of_forall fun y => ?_)
  simp only [Real.norm_eq_abs]
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]



private lemma fT_continuousOn (u : ℝ → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u) (Δ : ℝ) :
    ContinuousOn (fT u Δ) (Set.Ioi 0) := by
  have hu' : Continuous u := hu.continuous
  refine (Complex.continuous_ofReal.comp hu').continuousOn.mul ?_
  intro x hx
  exact ((Complex.continuous_ofReal.continuousAt).cpow continuousAt_const
    (Complex.ofReal_mem_slitPlane.mpr hx)).continuousWithinAt

private lemma fT_mellinConvergent (u : ℝ → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hsupp : HasCompactSupport u)
    (hpos : tsupport u ⊆ Set.Ioi 0) (Δ : ℝ) (s : ℂ) : MellinConvergent (fT u Δ) s := by
  unfold MellinConvergent
  have hKc : IsCompact (tsupport u) := hsupp.isCompact
  have hcont : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • fT u Δ t) (tsupport u) := by
    have h1 : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (s - 1)) (Set.Ioi 0) := by
      intro x hx
      exact ((Complex.continuous_ofReal.continuousAt).cpow continuousAt_const
        (Complex.ofReal_mem_slitPlane.mpr hx)).continuousWithinAt
    exact (h1.mono hpos).smul ((fT_continuousOn u hu Δ).mono hpos)
  have h2 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • fT u Δ t) (tsupport u) :=
    hcont.integrableOn_compact hKc
  refine h2.of_forall_diff_eq_zero measurableSet_Ioi (fun x hx => ?_)
  have : u x = 0 := image_eq_zero_of_notMem_tsupport hx.2
  simp [fT, this]

private lemma vertInt (u : ℝ → ℝ) (Mdiff : Differentiable ℂ (Mu u)) (C₃ : ℝ)
    (hM : ∀ σ' : ℝ, |σ'| ≤ 2 → ∀ t : ℝ,
      ‖Mu u ((σ' : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C₃ / (1 + |t|) ^ 3) (Δ : ℝ) :
    Complex.VerticalIntegrable (mellin (fT u Δ)) (2 : ℝ) := by
  unfold Complex.VerticalIntegrable
  have hcont : Continuous (fun y : ℝ => mellin (fT u Δ) (((2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
    have : (fun y : ℝ => mellin (fT u Δ) (((2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
        fun y : ℝ => Mu u (((2 : ℝ) : ℂ) + ((y + Δ : ℝ) : ℂ) * Complex.I) :=
      funext fun y => mellin_fT_line u Δ 2 y
    rw [this]
    exact Mdiff.continuous.comp (by fun_prop)
  refine Integrable.mono' (((integrable_inv_pow 3 (by norm_num)).comp_add_right Δ).const_mul C₃)
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  rw [mellin_fT_line]
  have h := hM 2 (by norm_num) (y + Δ)
  rw [div_eq_mul_inv] at h
  exact h

private noncomputable def phi0 (K Δ : ℝ) (t : ℝ) : ℝ := K * ((1 + |t + Δ|) ^ 2)⁻¹

private lemma phi0_tendsto (K Δ : ℝ) :
    Filter.Tendsto (phi0 K Δ) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (phi0 K Δ) Filter.atBot (nhds 0) := by
  constructor
  · have h : Filter.Tendsto (fun t : ℝ => (1 + |t + Δ|) ^ 2) Filter.atTop Filter.atTop :=
      (tendsto_pow_atTop (by norm_num)).comp (Filter.tendsto_atTop_add_const_left _ 1
        (tendsto_abs_atTop_atTop.comp (Filter.tendsto_atTop_add_const_right _ Δ Filter.tendsto_id)))
    have h' := (tendsto_inv_atTop_zero.comp h).const_mul K
    rw [mul_zero] at h'
    exact h'
  · have h : Filter.Tendsto (fun t : ℝ => (1 + |t + Δ|) ^ 2) Filter.atBot Filter.atTop :=
      (tendsto_pow_atTop (by norm_num)).comp (Filter.tendsto_atTop_add_const_left _ 1
        (tendsto_abs_atBot_atTop.comp (Filter.tendsto_atBot_add_const_right _ Δ Filter.tendsto_id)))
    have h' := (tendsto_inv_atTop_zero.comp h).const_mul K
    rw [mul_zero] at h'
    exact h'

private noncomputable def J (k : ℕ) : ℝ := ∫ y : ℝ, ((1 + |y|) ^ k)⁻¹

private lemma J_nonneg (k : ℕ) : 0 ≤ J k := integral_nonneg fun y => by positivity

private lemma Ypow (Y : ℝ) (hY : Real.exp 4 ≤ Y) :
    Y ^ (1 / 2 + 1 / Real.log Y) = Real.exp 1 * Real.sqrt Y := by
  have hY0 : 0 < Y := lt_of_lt_of_le (Real.exp_pos 4) hY
  have hlog4 : 4 ≤ Real.log Y := by
    have := Real.log_le_log (Real.exp_pos 4) hY
    rwa [Real.log_exp] at this
  have hlog : Real.log Y ≠ 0 := by positivity
  have e : Y ^ (1 / Real.log Y) = Real.exp 1 := by
    rw [Real.rpow_def_of_pos hY0]; congr 1; field_simp
  rw [Real.rpow_add hY0, e, ← Real.sqrt_eq_rpow]; ring

end S3

namespace S3

private noncomputable def Psi (u : ℝ → ℝ) (Δ Y : ℝ) (s : ℂ) : ℂ := (Y : ℂ) ^ s * mellin (fT u Δ) s

private noncomputable def FA (u : ℝ → ℝ) (Δ Y : ℝ) (s : ℂ) : ℂ :=
  Psi u Δ Y s * (-logDeriv riemannZeta₁ s)

private lemma g_ne (hGRH : ABCarmichael.GRHStatement) (s : ℂ) (hs : 1 / 2 < s.re) :
    riemannZeta₁ s ≠ 0 := by
  by_cases h1 : s = 1
  · subst h1; simp
  · have hz : riemannZeta s ≠ 0 := by
      have := hGRH 1 (1 : DirichletCharacter ℂ 1) s hs (by rintro ⟨-, h⟩; exact h1 h)
      rwa [DirichletCharacter.LFunction_modOne_eq] at this
    intro hg
    apply hz
    rw [riemannZeta_eq_inv_sub_mul h1, hg, mul_zero]

private lemma zeta_logderiv (s : ℂ) (hs : s ≠ 1) (hg : riemannZeta₁ s ≠ 0) :
    -deriv riemannZeta s / riemannZeta s = -logDeriv riemannZeta₁ s + (s - 1)⁻¹ := by
  have h1 : s - 1 ≠ 0 := sub_ne_zero_of_ne hs
  rw [deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hs, riemannZeta_eq_inv_sub_mul hs, logDeriv_apply]
  field_simp
  ring

private lemma Psi_diff (u : ℝ → ℝ) (Mdiff : Differentiable ℂ (Mu u)) (Δ Y : ℝ) (hY : 0 < Y) :
    Differentiable ℂ (Psi u Δ Y) := by
  have hm : (fun s : ℂ => mellin (fT u Δ) s) = fun s => Mu u (s + Δ * Complex.I) :=
    funext fun s => mellin_tw u Δ s
  have hmd : Differentiable ℂ (fun s : ℂ => mellin (fT u Δ) s) := by
    rw [hm]
    exact fun s => (Mdiff _).comp s (differentiableAt_id.add_const _)
  intro s
  have h1 : DifferentiableAt ℂ (fun s : ℂ => (Y : ℂ) ^ s) s :=
    differentiableAt_id.const_cpow (Or.inl (by exact_mod_cast hY.ne'))
  exact h1.mul (hmd s)

private lemma FA_diff (hGRH : ABCarmichael.GRHStatement) (u : ℝ → ℝ) (Mdiff : Differentiable ℂ (Mu u))
    (Δ Y : ℝ) (hY : 0 < Y) (a : ℝ) (ha : 1 / 2 < a) (s : ℂ) (hs : a ≤ s.re) :
    DifferentiableAt ℂ (FA u Δ Y) s := by
  have hne := g_ne hGRH s (by linarith)
  have h2 : DifferentiableAt ℂ (fun s : ℂ => -logDeriv riemannZeta₁ s) s := by
    have : (fun s : ℂ => -logDeriv riemannZeta₁ s) = fun s => -(deriv riemannZeta₁ s / riemannZeta₁ s) := by
      funext z; rw [logDeriv_apply]
    rw [this]
    exact ((differentiable_riemannZeta₁.deriv s).div (differentiable_riemannZeta₁ s) hne).neg
  exact (Psi_diff u Mdiff Δ Y hY s).mul h2

private lemma log_bound1 (Δ t : ℝ) :
    Real.log (9 * (4 + |t|) ^ 2) ≤ 5 * Real.log (3 * (1 + |Δ|)) + 2 * |t + Δ| := by
  have hd : 0 ≤ |Δ| := abs_nonneg Δ
  have hy : 0 ≤ |t + Δ| := abs_nonneg _
  have ht : |t| ≤ |t + Δ| + |Δ| := by
    have := abs_sub (t + Δ) Δ
    simpa using this
  have h1 : 9 * (4 + |t|) ^ 2 ≤ 9 * (4 + |Δ|) ^ 2 * (1 + |t + Δ|) ^ 2 := by
    have h : 4 + |t| ≤ (4 + |Δ|) * (1 + |t + Δ|) := by nlinarith
    have h0 : 0 ≤ 4 + |t| := by positivity
    calc 9 * (4 + |t|) ^ 2 ≤ 9 * ((4 + |Δ|) * (1 + |t + Δ|)) ^ 2 := by gcongr
      _ = _ := by ring
  have hpos1 : 0 < 9 * (4 + |Δ|) ^ 2 := by positivity
  have hpos2 : 0 < 9 * (4 + |t|) ^ 2 := by positivity
  have h2 : Real.log (9 * (4 + |t|) ^ 2) ≤
      Real.log (9 * (4 + |Δ|) ^ 2) + 2 * Real.log (1 + |t + Δ|) := by
    have e2 : 2 * Real.log (1 + |t + Δ|) = Real.log ((1 + |t + Δ|) ^ 2) := by
      rw [Real.log_pow]; norm_num
    rw [e2, ← Real.log_mul hpos1.ne' (by positivity)]
    exact Real.log_le_log hpos2 h1
  have h3 : Real.log (9 * (4 + |Δ|) ^ 2) ≤ 5 * Real.log (3 * (1 + |Δ|)) := by
    have hw : 1 ≤ 1 + |Δ| := by linarith
    have h5 : 9 * (4 + |Δ|) ^ 2 ≤ (3 * (1 + |Δ|)) ^ 5 := by
      have e1 : (4 + |Δ|) ^ 2 ≤ (4 * (1 + |Δ|)) ^ 2 := by
        have : 0 ≤ 4 + |Δ| := by positivity
        gcongr; linarith
      have e2 : (1 + |Δ|) ^ 2 ≤ (1 + |Δ|) ^ 5 := pow_le_pow_right₀ hw (by norm_num)
      have : (3 * (1 + |Δ|)) ^ 5 = 243 * (1 + |Δ|) ^ 5 := by ring
      rw [this]
      nlinarith
    have : 5 * Real.log (3 * (1 + |Δ|)) = Real.log ((3 * (1 + |Δ|)) ^ 5) := by
      rw [Real.log_pow]; norm_num
    rw [this]
    exact Real.log_le_log hpos1 h5
  have h6 : Real.log (1 + |t + Δ|) ≤ |t + Δ| := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + |t + Δ| by positivity)
    linarith
  linarith

private lemma one_le_logA1 (Δ : ℝ) : 1 ≤ Real.log (3 * (1 + |Δ|)) := by
  have hd : 0 ≤ |Δ| := abs_nonneg Δ
  have h3 : (3 : ℝ) ≤ 3 * (1 + |Δ|) := by nlinarith
  have h1 : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have := Real.log_le_log (by norm_num) h3
  linarith

private lemma FA_bound (hZ1 : Zeta1LogDerivStatement) (u : ℝ → ℝ) (C₃ : ℝ) (hC₃ : 0 ≤ C₃)
    (hM : ∀ σ' : ℝ, |σ'| ≤ 2 → ∀ t : ℝ,
      ‖Mu u ((σ' : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C₃ / (1 + |t|) ^ 3)
    (Δ Y : ℝ) (hY : Real.exp 4 ≤ Y) (σ t : ℝ) (h1 : 1 / 2 + 1 / Real.log Y ≤ σ) (h2 : σ ≤ 2) :
    ‖FA u Δ Y ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      Y ^ σ * (C₃ / (1 + |t + Δ|) ^ 3) * (12 * Real.log (9 * (4 + |t|) ^ 2) * (Real.log Y) ^ 2) := by
  have hY0 : 0 < Y := lt_of_lt_of_le (Real.exp_pos 4) hY
  have hlog4 : 4 ≤ Real.log Y := by
    have := Real.log_le_log (Real.exp_pos 4) hY
    rwa [Real.log_exp] at this
  have hlogpos : 0 < Real.log Y := by linarith
  have hσ : 1 / 2 < σ := by
    have : 0 < 1 / Real.log Y := by positivity
    linarith
  unfold FA Psi
  rw [norm_mul, norm_mul]
  have e1 : ‖(Y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ = Y ^ σ := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hY0]; simp
  have e2 : ‖mellin (fT u Δ) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C₃ / (1 + |t + Δ|) ^ 3 := by
    rw [mellin_fT_line]
    exact hM σ (abs_le.mpr ⟨by linarith, h2⟩) (t + Δ)
  have h3 := hZ1 σ t hσ h2
  have e3 : ‖-logDeriv riemannZeta₁ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ =
      ‖logDeriv riemannZeta₁ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := norm_neg _
  have hX : 0 ≤ Real.log (9 * (4 + |t|) ^ 2) := by
    apply Real.log_nonneg
    have : 0 ≤ |t| := abs_nonneg t
    nlinarith
  have h4 : 12 * Real.log (9 * (4 + |t|) ^ 2) / (σ - 1 / 2) ^ 2 ≤
      12 * Real.log (9 * (4 + |t|) ^ 2) * (Real.log Y) ^ 2 := by
    have hd : 0 < σ - 1 / 2 := by linarith
    have hone : 1 ≤ Real.log Y * (σ - 1 / 2) := by
      have := (div_le_iff₀ hlogpos).mp (show 1 / Real.log Y ≤ σ - 1 / 2 by linarith)
      linarith
    rw [div_le_iff₀ (by positivity)]
    have h5 : 1 ≤ (Real.log Y * (σ - 1 / 2)) ^ 2 := one_le_pow₀ hone
    calc 12 * Real.log (9 * (4 + |t|) ^ 2) = 12 * Real.log (9 * (4 + |t|) ^ 2) * 1 := by ring
      _ ≤ 12 * Real.log (9 * (4 + |t|) ^ 2) * (Real.log Y * (σ - 1 / 2)) ^ 2 := by gcongr
      _ = _ := by ring
  rw [e1]
  refine mul_le_mul (mul_le_mul le_rfl e2 (norm_nonneg _) (by positivity)) ?_ (norm_nonneg _)
    (by positivity)
  rw [e3]
  exact h3.trans h4

private lemma FA_major (hZ1 : Zeta1LogDerivStatement) (u : ℝ → ℝ) (C₃ : ℝ) (hC₃ : 0 ≤ C₃)
    (hM : ∀ σ' : ℝ, |σ'| ≤ 2 → ∀ t : ℝ,
      ‖Mu u ((σ' : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C₃ / (1 + |t|) ^ 3)
    (Δ Y : ℝ) (hY : Real.exp 4 ≤ Y) (σ t : ℝ) (h1 : 1 / 2 + 1 / Real.log Y ≤ σ) (h2 : σ ≤ 2) :
    ‖FA u Δ Y ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      phi0 (Y ^ 2 * C₃ * 12 * (Real.log Y) ^ 2 * (5 * Real.log (3 * (1 + |Δ|)) + 2)) Δ t := by
  have hY0 : 0 < Y := lt_of_lt_of_le (Real.exp_pos 4) hY
  have hY1 : 1 ≤ Y := by
    have := Real.add_one_le_exp 4
    linarith
  have hb := FA_bound hZ1 u C₃ hC₃ hM Δ Y hY σ t h1 h2
  have hlb := log_bound1 Δ t
  have hA := one_le_logA1 Δ
  set y := |t + Δ| with hy
  set L₀ := 5 * Real.log (3 * (1 + |Δ|)) with hL₀
  have hy0 : 0 ≤ y := abs_nonneg _
  have hL0 : 0 ≤ L₀ := by rw [hL₀]; linarith
  have hYσ : Y ^ σ ≤ Y ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 h2
  have hY2 : Y ^ (2 : ℝ) = Y ^ 2 := by norm_cast
  have hw : 0 < 1 + y := by positivity
  have hkey : ((1 + y) ^ 3)⁻¹ * (L₀ + 2 * y) ≤ (L₀ + 2) * ((1 + y) ^ 2)⁻¹ := by
    have hw' : 1 + y ≠ 0 := hw.ne'
    have : (L₀ + 2) * ((1 + y) ^ 2)⁻¹ = ((1 + y) ^ 3)⁻¹ * ((L₀ + 2) * (1 + y)) := by
      field_simp
    rw [this]
    gcongr
    nlinarith [mul_nonneg hL0 hy0]
  have hlogY : 0 ≤ (Real.log Y) ^ 2 := sq_nonneg _
  calc ‖FA u Δ Y ((σ : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ Y ^ σ * (C₃ / (1 + y) ^ 3) * (12 * Real.log (9 * (4 + |t|) ^ 2) * (Real.log Y) ^ 2) := hb
    _ ≤ Y ^ 2 * (C₃ / (1 + y) ^ 3) * (12 * (L₀ + 2 * y) * (Real.log Y) ^ 2) := by
        rw [← hY2]
        have hlog0 : 0 ≤ Real.log (9 * (4 + |t|) ^ 2) := by
          apply Real.log_nonneg
          have : 0 ≤ |t| := abs_nonneg t
          nlinarith
        gcongr
    _ = Y ^ 2 * C₃ * 12 * (Real.log Y) ^ 2 * (((1 + y) ^ 3)⁻¹ * (L₀ + 2 * y)) := by
        rw [div_eq_mul_inv]; ring
    _ ≤ Y ^ 2 * C₃ * 12 * (Real.log Y) ^ 2 * ((L₀ + 2) * ((1 + y) ^ 2)⁻¹) := by
        gcongr
    _ = _ := by unfold phi0; ring

private lemma FA_shift (hV : VLSStatement) (hGRH : ABCarmichael.GRHStatement)
    (hZ1 : Zeta1LogDerivStatement) (u : ℝ → ℝ) (Mdiff : Differentiable ℂ (Mu u)) (C₃ : ℝ)
    (hC₃ : 0 ≤ C₃)
    (hM : ∀ σ' : ℝ, |σ'| ≤ 2 → ∀ t : ℝ,
      ‖Mu u ((σ' : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C₃ / (1 + |t|) ^ 3)
    (Δ Y : ℝ) (hY : Real.exp 4 ≤ Y) :
    ∫ t : ℝ, FA u Δ Y (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
      ∫ t : ℝ, FA u Δ Y (((1 / 2 + 1 / Real.log Y : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
  have hY0 : 0 < Y := lt_of_lt_of_le (Real.exp_pos 4) hY
  have hlog4 : 4 ≤ Real.log Y := by
    have := Real.log_le_log (Real.exp_pos 4) hY
    rwa [Real.log_exp] at this
  have hlogpos : 0 < Real.log Y := by linarith
  have hσ1 : 0 < 1 / Real.log Y := by positivity
  unfold VLSStatement at hV
  refine hV (f := FA u Δ Y) (a := 1 / 2 + 1 / Real.log Y) (b := 2) (by
      have : 1 / Real.log Y ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hlog4
      linarith) ?_ ?_ ?_ ?_ ?_
    (φ := phi0 (Y ^ 2 * C₃ * 12 * (Real.log Y) ^ 2 * (5 * Real.log (3 * (1 + |Δ|)) + 2)) Δ)
  · intro s hs1 hs2
    exact FA_diff hGRH u Mdiff Δ Y hY0 (1 / 2 + 1 / Real.log Y) (by linarith) s hs1
  · exact ((integrable_inv_pow 2 le_rfl).comp_add_right Δ).const_mul _
  · intro σ t h1 h2
    exact FA_major hZ1 u C₃ hC₃ hM Δ Y hY σ t h1 h2
  · exact (phi0_tendsto _ _).1
  · exact (phi0_tendsto _ _).2

private lemma FA_line_integrable (hGRH : ABCarmichael.GRHStatement)
    (hZ1 : Zeta1LogDerivStatement) (u : ℝ → ℝ) (Mdiff : Differentiable ℂ (Mu u)) (C₃ : ℝ)
    (hC₃ : 0 ≤ C₃)
    (hM : ∀ σ' : ℝ, |σ'| ≤ 2 → ∀ t : ℝ,
      ‖Mu u ((σ' : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C₃ / (1 + |t|) ^ 3)
    (Δ Y : ℝ) (hY : Real.exp 4 ≤ Y) (σ : ℝ) (h1 : 1 / 2 + 1 / Real.log Y ≤ σ) (h2 : σ ≤ 2) :
    Integrable (fun t : ℝ => FA u Δ Y ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  have hY0 : 0 < Y := lt_of_lt_of_le (Real.exp_pos 4) hY
  have hlog4 : 4 ≤ Real.log Y := by
    have := Real.log_le_log (Real.exp_pos 4) hY
    rwa [Real.log_exp] at this
  have hσ1 : 0 < 1 / Real.log Y := by positivity
  have hcont : Continuous (fun t : ℝ => FA u Δ Y ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hd := FA_diff hGRH u Mdiff Δ Y hY0 (1 / 2 + 1 / Real.log Y) (by linarith)
      ((σ : ℂ) + (t : ℂ) * Complex.I) (by simpa using h1)
    exact ContinuousAt.comp (g := FA u Δ Y) (f := fun t : ℝ => (σ : ℂ) + (t : ℂ) * Complex.I)
      hd.continuousAt (by fun_prop)
  refine Integrable.mono' (((integrable_inv_pow 2 le_rfl).comp_add_right Δ).const_mul
    (Y ^ 2 * C₃ * 12 * (Real.log Y) ^ 2 * (5 * Real.log (3 * (1 + |Δ|)) + 2)))
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  exact FA_major hZ1 u C₃ hC₃ hM Δ Y hY σ t h1 h2

private lemma FA_line_bound (hZ1 : Zeta1LogDerivStatement) (u : ℝ → ℝ) (C₃ : ℝ) (hC₃ : 0 ≤ C₃)
    (hM : ∀ σ' : ℝ, |σ'| ≤ 2 → ∀ t : ℝ,
      ‖Mu u ((σ' : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C₃ / (1 + |t|) ^ 3)
    (Δ Y : ℝ) (hY : Real.exp 4 ≤ Y) :
    ‖∫ t : ℝ, FA u Δ Y (((1 / 2 + 1 / Real.log Y : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (Real.exp 1 * 12 * C₃ * (5 * J 3 + 2 * J 2)) * Real.sqrt Y * (Real.log Y) ^ 2 *
        Real.log (3 * (1 + |Δ|)) := by
  have hY0 : 0 < Y := lt_of_lt_of_le (Real.exp_pos 4) hY
  have hlog4 : 4 ≤ Real.log Y := by
    have := Real.log_le_log (Real.exp_pos 4) hY
    rwa [Real.log_exp] at this
  have hσ1 : 0 < 1 / Real.log Y := by positivity
  have hσ2 : 1 / Real.log Y ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hlog4
  have hA := one_le_logA1 Δ
  set A := Real.log (3 * (1 + |Δ|)) with hAdef
  set K₁ := Real.exp 1 * Real.sqrt Y * C₃ * 12 * (Real.log Y) ^ 2 with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hpt : ∀ t : ℝ, ‖FA u Δ Y (((1 / 2 + 1 / Real.log Y : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      K₁ * ((5 * A) * ((1 + |t + Δ|) ^ 3)⁻¹ + 2 * ((1 + |t + Δ|) ^ 2)⁻¹) := by
    intro t
    have hb := FA_bound hZ1 u C₃ hC₃ hM Δ Y hY (1 / 2 + 1 / Real.log Y) t le_rfl
      (by linarith)
    have hlb := log_bound1 Δ t
    rw [Ypow Y hY] at hb
    set y := |t + Δ| with hy
    have hy0 : 0 ≤ y := abs_nonneg _
    have hw : 0 < 1 + y := by positivity
    have hlog0 : 0 ≤ Real.log (9 * (4 + |t|) ^ 2) := by
      apply Real.log_nonneg
      have : 0 ≤ |t| := abs_nonneg t
      nlinarith
    have hkey : ((1 + y) ^ 3)⁻¹ * y ≤ ((1 + y) ^ 2)⁻¹ := by
      have hw' : 1 + y ≠ 0 := hw.ne'
      have : ((1 + y) ^ 2)⁻¹ = ((1 + y) ^ 3)⁻¹ * (1 + y) := by field_simp
      rw [this]
      gcongr
      linarith
    calc _ ≤ Real.exp 1 * Real.sqrt Y * (C₃ / (1 + y) ^ 3) *
          (12 * Real.log (9 * (4 + |t|) ^ 2) * (Real.log Y) ^ 2) := hb
      _ ≤ Real.exp 1 * Real.sqrt Y * (C₃ / (1 + y) ^ 3) *
          (12 * (5 * A + 2 * y) * (Real.log Y) ^ 2) := by gcongr
      _ = K₁ * (((1 + y) ^ 3)⁻¹ * (5 * A + 2 * y)) := by rw [hK₁, div_eq_mul_inv]; ring
      _ ≤ K₁ * ((5 * A) * ((1 + y) ^ 3)⁻¹ + 2 * ((1 + y) ^ 2)⁻¹) := by
          gcongr
          nlinarith [hkey]
  have i3 := (integrable_inv_pow 3 (by norm_num)).comp_add_right Δ
  have i2 := (integrable_inv_pow 2 le_rfl).comp_add_right Δ
  have eJ3 : ∫ t : ℝ, ((1 + |t + Δ|) ^ 3)⁻¹ = J 3 :=
    integral_add_right_eq_self (fun y : ℝ => ((1 + |y|) ^ 3)⁻¹) Δ
  have eJ2 : ∫ t : ℝ, ((1 + |t + Δ|) ^ 2)⁻¹ = J 2 :=
    integral_add_right_eq_self (fun y : ℝ => ((1 + |y|) ^ 2)⁻¹) Δ
  calc _ ≤ ∫ t : ℝ, K₁ * ((5 * A) * ((1 + |t + Δ|) ^ 3)⁻¹ + 2 * ((1 + |t + Δ|) ^ 2)⁻¹) :=
        norm_integral_le_of_norm_le ((i3.const_mul (5 * A)).add (i2.const_mul 2) |>.const_mul K₁)
          (Filter.Eventually.of_forall hpt)
    _ = K₁ * ((5 * A) * J 3 + 2 * J 2) := by
        rw [integral_const_mul, integral_add (i3.const_mul _) (i2.const_mul _), integral_const_mul,
          integral_const_mul, eJ3, eJ2]
    _ ≤ K₁ * ((5 * J 3 + 2 * J 2) * A) := by
        gcongr
        nlinarith [J_nonneg 2, J_nonneg 3]
    _ = _ := by rw [hK₁]; ring

end S3

namespace S3

open MeasureTheory

private lemma cauchy_int (a : ℝ) (ha : a ≠ 0) :
    Integrable (fun t : ℝ => a / (a ^ 2 + t ^ 2)) ∧
    ∫ t : ℝ, a / (a ^ 2 + t ^ 2) = if 0 < a then Real.pi else -Real.pi := by
  have e : (fun t : ℝ => a / (a ^ 2 + t ^ 2)) = fun t => a⁻¹ * (1 + (a⁻¹ * t) ^ 2)⁻¹ := by
    funext t
    have : a ^ 2 + t ^ 2 = a ^ 2 * (1 + (a⁻¹ * t) ^ 2) := by field_simp
    rw [this]; field_simp
  rw [e]
  have hi : Integrable (fun t : ℝ => (1 + (a⁻¹ * t) ^ 2)⁻¹) :=
    (integrable_comp_mul_left_iff (fun y : ℝ => (1 + y ^ 2)⁻¹) (inv_ne_zero ha)).2
      integrable_inv_one_add_sq
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun y : ℝ => (1 + y ^ 2)⁻¹) a⁻¹,
    integral_univ_inv_one_add_sq]
  simp only [inv_inv, smul_eq_mul]
  split_ifs with h
  · rw [abs_of_pos h]; field_simp
  · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp h) ha)]; field_simp

private lemma inv_sym (a t : ℝ) (ha : a ≠ 0) :
    ((a : ℂ) + (t : ℂ) * Complex.I)⁻¹ + ((a : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)⁻¹ =
      ((2 * (a / (a ^ 2 + t ^ 2)) : ℝ) : ℂ) := by
  have hpos : 0 < a ^ 2 + t ^ 2 := by positivity
  have hne1 : (a : ℂ) + (t : ℂ) * Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; exact ha this
  have hne2 : (a : ℂ) + ((-t : ℝ) : ℂ) * Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; exact ha this
  have key : ((a : ℂ) + (t : ℂ) * Complex.I) * ((a : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) =
      ((a : ℂ) ^ 2 + (t : ℂ) ^ 2) := by
    push_cast
    linear_combination (-(t : ℂ) ^ 2) * Complex.I_sq
  have hden : ((a : ℂ) ^ 2 + (t : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hpos.ne'
  rw [inv_add_inv hne1 hne2, key]
  have hs : ((a : ℂ) + (t : ℂ) * Complex.I) + ((a : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) = 2 * a := by
    push_cast; ring
  rw [hs]
  push_cast
  ring

private lemma rr_integral (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hint : Integrable (fun t : ℝ => ((a : ℂ) + (t : ℂ) * Complex.I)⁻¹ -
      ((b : ℂ) + (t : ℂ) * Complex.I)⁻¹)) :
    ∫ t : ℝ, (((a : ℂ) + (t : ℂ) * Complex.I)⁻¹ - ((b : ℂ) + (t : ℂ) * Complex.I)⁻¹) =
      (((if 0 < a then Real.pi else -Real.pi) - (if 0 < b then Real.pi else -Real.pi) : ℝ) : ℂ) := by
  set f : ℝ → ℂ := fun t => ((a : ℂ) + (t : ℂ) * Complex.I)⁻¹ - ((b : ℂ) + (t : ℂ) * Complex.I)⁻¹
    with hf
  have hneg : ∫ t : ℝ, f (-t) = ∫ t : ℝ, f t := integral_neg_eq_self f volume
  have hsum : ∫ t : ℝ, (f t + f (-t)) = (∫ t : ℝ, f t) + ∫ t : ℝ, f (-t) :=
    integral_add hint (hint.comp_neg)
  have hpt : ∀ t : ℝ, f t + f (-t) =
      ((2 * (a / (a ^ 2 + t ^ 2)) - 2 * (b / (b ^ 2 + t ^ 2)) : ℝ) : ℂ) := by
    intro t
    have h1 := inv_sym a t ha
    have h2 := inv_sym b t hb
    simp only [hf]
    push_cast at h1 h2 ⊢
    linear_combination h1 - h2
  have hca := cauchy_int a ha
  have hcb := cauchy_int b hb
  have hreal : ∫ t : ℝ, (2 * (a / (a ^ 2 + t ^ 2)) - 2 * (b / (b ^ 2 + t ^ 2))) =
      2 * ((if 0 < a then Real.pi else -Real.pi) - (if 0 < b then Real.pi else -Real.pi)) := by
    rw [integral_sub (hca.1.const_mul 2) (hcb.1.const_mul 2), integral_const_mul,
      integral_const_mul, hca.2, hcb.2]
    ring
  have h3 : ∫ t : ℝ, (f t + f (-t)) =
      (((2 * ((if 0 < a then Real.pi else -Real.pi) - (if 0 < b then Real.pi else -Real.pi)) : ℝ)) : ℂ) := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_complex_ofReal, hreal]
  rw [hsum, hneg] at h3
  have : (2 : ℂ) * ∫ t : ℝ, f t = 2 * (((if 0 < a then Real.pi else -Real.pi) -
      (if 0 < b then Real.pi else -Real.pi) : ℝ) : ℂ) := by
    push_cast at h3 ⊢; rw [two_mul]; exact h3
  exact mul_left_cancel₀ (two_ne_zero) this

end S3

namespace S3

private noncomputable def FB (u : ℝ → ℝ) (Δ Y : ℝ) (s : ℂ) : ℂ := Psi u Δ Y s / (s - 1)

private noncomputable def rr (s : ℂ) : ℂ := (s - 1)⁻¹ - (s - 4)⁻¹

private noncomputable def HH (u : ℝ → ℝ) (Δ Y : ℝ) (s : ℂ) : ℂ :=
  dslope (Psi u Δ Y) 1 s + Psi u Δ Y 1 / (s - 4)

private lemma HH_diff (u : ℝ → ℝ) (Mdiff : Differentiable ℂ (Mu u)) (Δ Y : ℝ) (hY : 0 < Y)
    (s : ℂ) (hs : s ≠ 4) : DifferentiableAt ℂ (HH u Δ Y) s := by
  have hΨ := Psi_diff u Mdiff Δ Y hY
  have hds : DifferentiableAt ℂ (dslope (Psi u Δ Y) 1) s := by
    have := (Complex.differentiableOn_dslope (f := Psi u Δ Y) (s := Set.univ) (c := 1)
      Filter.univ_mem).mpr hΨ.differentiableOn
    exact (this s (Set.mem_univ _)).differentiableAt Filter.univ_mem
  have h2 : DifferentiableAt ℂ (fun s : ℂ => Psi u Δ Y 1 / (s - 4)) s :=
    DifferentiableAt.div (differentiableAt_const _) (by fun_prop) (sub_ne_zero.mpr hs)
  exact hds.add h2

private lemma FB_eq (u : ℝ → ℝ) (Δ Y : ℝ) (s : ℂ) (h1 : s ≠ 1) (h4 : s ≠ 4) :
    FB u Δ Y s = HH u Δ Y s + Psi u Δ Y 1 * rr s := by
  have e1 : s - 1 ≠ 0 := sub_ne_zero_of_ne h1
  have e4 : s - 4 ≠ 0 := sub_ne_zero_of_ne h4
  unfold FB HH rr
  rw [dslope_of_ne _ h1, slope_def_field]
  field_simp
  ring

private lemma norm_lb (σ t d : ℝ) (hd : 1 / 4 ≤ |σ - d|) :
    (1 + |t|) / 8 ≤ ‖((σ : ℂ) + (t : ℂ) * Complex.I) - (d : ℂ)‖ := by
  have h1 : |σ - d| ≤ ‖((σ : ℂ) + (t : ℂ) * Complex.I) - (d : ℂ)‖ := by
    have := Complex.abs_re_le_norm (((σ : ℂ) + (t : ℂ) * Complex.I) - (d : ℂ))
    simpa using this
  have h2 : |t| ≤ ‖((σ : ℂ) + (t : ℂ) * Complex.I) - (d : ℂ)‖ := by
    have := Complex.abs_im_le_norm (((σ : ℂ) + (t : ℂ) * Complex.I) - (d : ℂ))
    simpa using this
  have h0 : 0 ≤ |t| := abs_nonneg t
  rcases le_total |t| 1 with h | h
  · linarith
  · linarith

private lemma rr_norm_gen (s : ℂ) (A : ℝ) (hA : 0 < A) (h1 : A ≤ ‖s - 1‖) (h4 : A ≤ ‖s - 4‖) :
    ‖rr s‖ ≤ 3 / A ^ 2 := by
  have e1 : s - 1 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hA h1)
  have e4 : s - 4 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hA h4)
  have : rr s = -3 * ((s - 1)⁻¹ * (s - 4)⁻¹) := by
    unfold rr; field_simp; ring
  rw [this, norm_mul, norm_mul, norm_inv, norm_inv]
  have a1 : ‖s - 1‖⁻¹ ≤ A⁻¹ := inv_anti₀ hA h1
  have a4 : ‖s - 4‖⁻¹ ≤ A⁻¹ := inv_anti₀ hA h4
  calc ‖(-3 : ℂ)‖ * (‖s - 1‖⁻¹ * ‖s - 4‖⁻¹) ≤ 3 * (A⁻¹ * A⁻¹) := by
        simp only [norm_neg, Complex.norm_ofNat]
        gcongr
    _ = 3 / A ^ 2 := by field_simp

private lemma rr_line_norm (σ t : ℝ) (h1 : 1 / 4 ≤ |σ - 1|) (h4 : 1 / 4 ≤ |σ - 4|) :
    ‖rr ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 192 * ((1 + |t|) ^ 2)⁻¹ := by
  have l1 := norm_lb σ t 1 h1
  have l4 := norm_lb σ t 4 h4
  have h0 : 0 ≤ |t| := abs_nonneg t
  have l1' : (1 + |t|) / 8 ≤ ‖((σ : ℂ) + (t : ℂ) * Complex.I) - 1‖ := by simpa using l1
  have l4' : (1 + |t|) / 8 ≤ ‖((σ : ℂ) + (t : ℂ) * Complex.I) - 4‖ := by simpa using l4
  refine (rr_norm_gen _ ((1 + |t|) / 8) (by positivity) l1' l4').trans_eq ?_
  field_simp <;> ring

private lemma rr_line_integrable (σ : ℝ) (h1 : 1 / 4 ≤ |σ - 1|) (h4 : 1 / 4 ≤ |σ - 4|) :
    Integrable (fun t : ℝ => rr ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  have hne : ∀ d : ℝ, 1 / 4 ≤ |σ - d| → ∀ t : ℝ,
      ((σ : ℂ) + (t : ℂ) * Complex.I) - (d : ℂ) ≠ 0 := by
    intro d hd t h
    have := congrArg Complex.re h
    simp at this
    have hσe : σ = d := by linarith
    rw [hσe, sub_self, abs_zero] at hd; norm_num at hd
  have hcont : Continuous (fun t : ℝ => rr ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
    unfold rr
    refine Continuous.sub ?_ ?_
    · refine continuous_iff_continuousAt.2 fun t => ?_
      have := hne 1 h1 t
      simp only [Complex.ofReal_one] at this
      exact ContinuousAt.inv₀ (by fun_prop) this
    · refine continuous_iff_continuousAt.2 fun t => ?_
      have := hne 4 h4 t
      simp only [Complex.ofReal_ofNat] at this
      exact ContinuousAt.inv₀ (by fun_prop) this
  refine Integrable.mono' ((integrable_inv_pow 2 le_rfl).const_mul 192)
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  exact rr_line_norm σ t h1 h4

private lemma Psi_bound (u : ℝ → ℝ) (C₃ : ℝ)
    (hM : ∀ σ' : ℝ, |σ'| ≤ 2 → ∀ t : ℝ,
      ‖Mu u ((σ' : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C₃ / (1 + |t|) ^ 3)
    (Δ Y : ℝ) (hY : 0 < Y) (σ t : ℝ) (hσ : |σ| ≤ 2) :
    ‖Psi u Δ Y ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ Y ^ σ * (C₃ / (1 + |t + Δ|) ^ 3) := by
  unfold Psi
  rw [norm_mul]
  have e1 : ‖(Y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ = Y ^ σ := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hY]; simp
  rw [e1, mellin_fT_line]
  exact mul_le_mul_of_nonneg_left (hM σ hσ (t + Δ)) (by positivity)

private lemma FB_line_bound (u : ℝ → ℝ) (C₃ : ℝ)
    (hM : ∀ σ' : ℝ, |σ'| ≤ 2 → ∀ t : ℝ,
      ‖Mu u ((σ' : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C₃ / (1 + |t|) ^ 3)
    (Δ Y : ℝ) (hY : 0 < Y) (σ t : ℝ) (hσ : |σ| ≤ 2) (h1 : 1 / 4 ≤ |σ - 1|) :
    ‖FB u Δ Y ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      4 * (Y ^ σ * (C₃ / (1 + |t + Δ|) ^ 3)) := by
  unfold FB
  rw [norm_div]
  have l1 : 1 / 4 ≤ ‖((σ : ℂ) + (t : ℂ) * Complex.I) - 1‖ := by
    have := Complex.abs_re_le_norm (((σ : ℂ) + (t : ℂ) * Complex.I) - 1)
    simp at this
    linarith
  have hb := Psi_bound u C₃ hM Δ Y hY σ t hσ
  have hpos : 0 < ‖((σ : ℂ) + (t : ℂ) * Complex.I) - 1‖ := by linarith
  rw [div_le_iff₀ hpos]
  calc ‖Psi u Δ Y ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ Y ^ σ * (C₃ / (1 + |t + Δ|) ^ 3) := hb
    _ ≤ 4 * (Y ^ σ * (C₃ / (1 + |t + Δ|) ^ 3)) * ‖((σ : ℂ) + (t : ℂ) * Complex.I) - 1‖ := by
      have h0 : 0 ≤ Y ^ σ * (C₃ / (1 + |t + Δ|) ^ 3) := le_trans (norm_nonneg _) hb
      nlinarith [mul_nonneg h0 (sub_nonneg.2 l1)]

private lemma FB_line_integrable (u : ℝ → ℝ) (Mdiff : Differentiable ℂ (Mu u)) (C₃ : ℝ)
    (hM : ∀ σ' : ℝ, |σ'| ≤ 2 → ∀ t : ℝ,
      ‖Mu u ((σ' : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C₃ / (1 + |t|) ^ 3)
    (Δ Y : ℝ) (hY : 0 < Y) (σ : ℝ) (hσ : |σ| ≤ 2) (h1 : 1 / 4 ≤ |σ - 1|) :
    Integrable (fun t : ℝ => FB u Δ Y ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  have hne : ∀ t : ℝ, ((σ : ℂ) + (t : ℂ) * Complex.I) - 1 ≠ 0 := by
    intro t h
    have := congrArg Complex.re h
    simp at this
    have hσe : σ = 1 := by linarith
    rw [hσe, sub_self, abs_zero] at h1; norm_num at h1
  have hcont : Continuous (fun t : ℝ => FB u Δ Y ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
    unfold FB
    refine continuous_iff_continuousAt.2 fun t => ?_
    refine ContinuousAt.div ?_ (by fun_prop) (hne t)
    exact ContinuousAt.comp (g := Psi u Δ Y) (f := fun t : ℝ => (σ : ℂ) + (t : ℂ) * Complex.I)
      (Psi_diff u Mdiff Δ Y hY _).continuousAt (by fun_prop)
  refine Integrable.mono' (((integrable_inv_pow 3 (by norm_num)).comp_add_right Δ).const_mul
    (4 * Y ^ σ * C₃)) hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  have := FB_line_bound u C₃ hM Δ Y hY σ t hσ h1
  calc _ ≤ _ := this
    _ = 4 * Y ^ σ * C₃ * ((1 + |t + Δ|) ^ 3)⁻¹ := by rw [div_eq_mul_inv]; ring

end S3

namespace S3

private lemma phi0_integrable (K Δ : ℝ) : Integrable (phi0 K Δ) := by
  unfold phi0
  exact ((integrable_inv_pow 2 le_rfl).comp_add_right Δ).const_mul K

private lemma phi0_nonneg (K Δ t : ℝ) (hK : 0 ≤ K) : 0 ≤ phi0 K Δ t := by
  unfold phi0; positivity

private lemma HH_local (u : ℝ → ℝ) (Mdiff : Differentiable ℂ (Mu u)) (Δ Y : ℝ) (hY : 0 < Y) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ s : ℂ, ‖s - 1‖ ≤ 1 → ‖HH u Δ Y s‖ ≤ K₀ := by
  have h3 : ‖(4 : ℂ) - 1‖ = 3 := by
    rw [show (4 : ℂ) - 1 = ((3 : ℝ) : ℂ) by push_cast; norm_num]; simp
  have hcont : ContinuousOn (HH u Δ Y) (Metric.closedBall (1 : ℂ) 1) := by
    intro s hs
    have hs4 : s ≠ 4 := by
      intro h
      rw [Metric.mem_closedBall, dist_eq_norm, h, h3] at hs
      linarith
    exact (HH_diff u Mdiff Δ Y hY s hs4).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_closedBall (1 : ℂ) 1).exists_bound_of_continuousOn hcont
  refine ⟨max C 0, le_max_right _ _, fun s hs => ?_⟩
  exact (hC s (by simpa [Metric.mem_closedBall, dist_eq_norm] using hs)).trans (le_max_left _ _)

private lemma HH_strip (u : ℝ → ℝ) (C₃ : ℝ) (hC₃ : 0 ≤ C₃)
    (hM : ∀ σ' : ℝ, |σ'| ≤ 2 → ∀ t : ℝ,
      ‖Mu u ((σ' : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C₃ / (1 + |t|) ^ 3)
    (Δ Y : ℝ) (hY : Real.exp 4 ≤ Y) (K₀ : ℝ) (hK₀ : 0 ≤ K₀)
    (hK : ∀ s : ℂ, ‖s - 1‖ ≤ 1 → ‖HH u Δ Y s‖ ≤ K₀) (σ t : ℝ)
    (h1 : 1 / 2 + 1 / Real.log Y ≤ σ) (h2 : σ ≤ 2) :
    ‖HH u Δ Y ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      phi0 (Y ^ 2 * C₃) Δ t + phi0 (12 * ‖Psi u Δ Y 1‖ + 4 * K₀) 0 t := by
  have hY0 : 0 < Y := lt_of_lt_of_le (Real.exp_pos 4) hY
  have hY1 : 1 ≤ Y := by
    have := Real.add_one_le_exp 4
    linarith
  have hlog4 : 4 ≤ Real.log Y := by
    have := Real.log_le_log (Real.exp_pos 4) hY
    rwa [Real.log_exp] at this
  have hσ1 : 0 < 1 / Real.log Y := by positivity
  have hσ : 0 < σ := by linarith
  have hnn : ‖Psi u Δ Y 1‖ ≥ 0 := norm_nonneg _
  have p1 : 0 ≤ phi0 (Y ^ 2 * C₃) Δ t := phi0_nonneg _ _ _ (by positivity)
  have p2 : 0 ≤ phi0 (12 * ‖Psi u Δ Y 1‖ + 4 * K₀) 0 t := phi0_nonneg _ _ _ (by positivity)
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I with hs
  have him : |t| ≤ ‖s - 1‖ := by
    have := Complex.abs_im_le_norm (s - 1)
    simpa [hs] using this
  have hre : |σ - 1| ≤ ‖s - 1‖ := by
    have := Complex.abs_re_le_norm (s - 1)
    simpa [hs] using this
  by_cases hsn : ‖s - 1‖ ≤ 1
  · have hb := hK s hsn
    have ht : |t| ≤ 1 := him.trans hsn
    have h0 : 0 ≤ |t| := abs_nonneg t
    have hq : (4 : ℝ)⁻¹ ≤ ((1 + |t + 0|) ^ 2)⁻¹ := by
      rw [add_zero]
      apply inv_anti₀ (by positivity)
      nlinarith
    have : K₀ ≤ phi0 (12 * ‖Psi u Δ Y 1‖ + 4 * K₀) 0 t := by
      unfold phi0
      calc K₀ = (4 * K₀) * 4⁻¹ := by ring
        _ ≤ (12 * ‖Psi u Δ Y 1‖ + 4 * K₀) * ((1 + |t + 0|) ^ 2)⁻¹ := by
          apply mul_le_mul (by linarith) hq (by positivity) (by positivity)
    linarith
  · replace hsn := not_le.mp hsn
    have hs1 : s ≠ 1 := by intro h; rw [h, sub_self, norm_zero] at hsn; linarith
    have hs4 : s ≠ 4 := by
      intro h
      have := congrArg Complex.re h
      simp [hs] at this
      linarith
    have heq := FB_eq u Δ Y s hs1 hs4
    have hHH : HH u Δ Y s = FB u Δ Y s - Psi u Δ Y 1 * rr s := by rw [heq]; ring
    have hFB : ‖FB u Δ Y s‖ ≤ Y ^ 2 * C₃ * ((1 + |t + Δ|) ^ 2)⁻¹ := by
      unfold FB
      rw [norm_div]
      have hb := Psi_bound u C₃ hM Δ Y hY0 σ t (abs_le.mpr ⟨by linarith, h2⟩)
      have hYσ : Y ^ σ ≤ Y ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 h2
      have hY2 : Y ^ (2 : ℝ) = Y ^ 2 := by norm_cast
      have hy0 : 0 ≤ |t + Δ| := abs_nonneg _
      have hw : (1 : ℝ) ≤ 1 + |t + Δ| := by linarith
      have hcub : C₃ / (1 + |t + Δ|) ^ 3 ≤ C₃ * ((1 + |t + Δ|) ^ 2)⁻¹ := by
        rw [div_eq_mul_inv]
        apply mul_le_mul_of_nonneg_left _ hC₃
        apply inv_anti₀ (by positivity)
        exact pow_le_pow_right₀ hw (by norm_num)
      calc ‖Psi u Δ Y s‖ / ‖s - 1‖ ≤ ‖Psi u Δ Y s‖ :=
            div_le_self (norm_nonneg _) hsn.le
        _ ≤ Y ^ σ * (C₃ / (1 + |t + Δ|) ^ 3) := hb
        _ ≤ Y ^ 2 * (C₃ * ((1 + |t + Δ|) ^ 2)⁻¹) := by
            rw [← hY2]
            have : 0 ≤ C₃ / (1 + |t + Δ|) ^ 3 := by positivity
            calc Y ^ σ * (C₃ / (1 + |t + Δ|) ^ 3) ≤ Y ^ (2 : ℝ) * (C₃ / (1 + |t + Δ|) ^ 3) :=
                  mul_le_mul_of_nonneg_right hYσ this
              _ ≤ _ := mul_le_mul_of_nonneg_left hcub (by positivity)
        _ = _ := by ring
    have hrr : ‖rr s‖ ≤ 12 * ((1 + |t|) ^ 2)⁻¹ := by
      have h4 : 2 ≤ ‖s - 4‖ := by
        have := Complex.abs_re_le_norm (s - 4)
        have h5 : |σ - 4| ≥ 2 := by
          rw [ge_iff_le, le_abs]; right; linarith
        simp [hs] at this
        linarith
      have h4' : |t| ≤ ‖s - 4‖ := by
        have := Complex.abs_im_le_norm (s - 4)
        simpa [hs] using this
      have a1 : (1 + |t|) / 2 ≤ ‖s - 1‖ := by linarith
      have a4 : (1 + |t|) / 2 ≤ ‖s - 4‖ := by linarith [abs_nonneg t]
      refine (rr_norm_gen s ((1 + |t|) / 2) (by positivity) a1 a4).trans_eq ?_
      field_simp <;> ring
    rw [hHH]
    calc ‖FB u Δ Y s - Psi u Δ Y 1 * rr s‖ ≤ ‖FB u Δ Y s‖ + ‖Psi u Δ Y 1 * rr s‖ := norm_sub_le _ _
      _ ≤ Y ^ 2 * C₃ * ((1 + |t + Δ|) ^ 2)⁻¹ + ‖Psi u Δ Y 1‖ * (12 * ((1 + |t|) ^ 2)⁻¹) := by
          rw [norm_mul]
          gcongr
      _ ≤ _ := by
          unfold phi0
          rw [add_zero]
          have : 0 ≤ ((1 + |t|) ^ 2)⁻¹ := by positivity
          nlinarith [mul_nonneg hK₀ this]

private lemma HH_shift (hV : VLSStatement) (u : ℝ → ℝ) (Mdiff : Differentiable ℂ (Mu u)) (C₃ : ℝ)
    (hC₃ : 0 ≤ C₃)
    (hM : ∀ σ' : ℝ, |σ'| ≤ 2 → ∀ t : ℝ,
      ‖Mu u ((σ' : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C₃ / (1 + |t|) ^ 3)
    (Δ Y : ℝ) (hY : Real.exp 4 ≤ Y) :
    ∫ t : ℝ, HH u Δ Y (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
      ∫ t : ℝ, HH u Δ Y (((1 / 2 + 1 / Real.log Y : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
  have hY0 : 0 < Y := lt_of_lt_of_le (Real.exp_pos 4) hY
  have hlog4 : 4 ≤ Real.log Y := by
    have := Real.log_le_log (Real.exp_pos 4) hY
    rwa [Real.log_exp] at this
  have hσ1 : 0 < 1 / Real.log Y := by positivity
  have hσ2 : 1 / Real.log Y ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hlog4
  obtain ⟨K₀, hK₀, hK⟩ := HH_local u Mdiff Δ Y hY0
  unfold VLSStatement at hV
  refine hV (f := HH u Δ Y) (a := 1 / 2 + 1 / Real.log Y) (b := 2) (by linarith) ?_ ?_ ?_ ?_ ?_
    (φ := fun t => phi0 (Y ^ 2 * C₃) Δ t + phi0 (12 * ‖Psi u Δ Y 1‖ + 4 * K₀) 0 t)
  · intro s hs1 hs2
    refine HH_diff u Mdiff Δ Y hY0 s ?_
    intro h
    rw [h] at hs2
    norm_num at hs2
  · exact (phi0_integrable _ _).add (phi0_integrable _ _)
  · intro σ t h1 h2
    exact HH_strip u C₃ hC₃ hM Δ Y hY K₀ hK₀ hK σ t h1 h2
  · simpa using (phi0_tendsto (Y ^ 2 * C₃) Δ).1.add
      (phi0_tendsto (12 * ‖Psi u Δ Y 1‖ + 4 * K₀) 0).1
  · simpa using (phi0_tendsto (Y ^ 2 * C₃) Δ).2.add
      (phi0_tendsto (12 * ‖Psi u Δ Y 1‖ + 4 * K₀) 0).2

end S3

namespace S3

private lemma rr_val (σ : ℝ) (h1 : 1 / 4 ≤ |σ - 1|) (h4 : 1 / 4 ≤ |σ - 4|) :
    ∫ t : ℝ, rr ((σ : ℂ) + (t : ℂ) * Complex.I) =
      (((if 0 < σ - 1 then Real.pi else -Real.pi) -
        (if 0 < σ - 4 then Real.pi else -Real.pi) : ℝ) : ℂ) := by
  have ha : σ - 1 ≠ 0 := by intro h; rw [h, abs_zero] at h1; norm_num at h1
  have hb : σ - 4 ≠ 0 := by intro h; rw [h, abs_zero] at h4; norm_num at h4
  have e : ∀ t : ℝ, rr ((σ : ℂ) + (t : ℂ) * Complex.I) =
      (((σ - 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I)⁻¹ - (((σ - 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)⁻¹ := by
    intro t
    unfold rr
    rw [show (σ : ℂ) + (t : ℂ) * Complex.I - 1 = ((σ - 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I by
        push_cast; ring,
      show (σ : ℂ) + (t : ℂ) * Complex.I - 4 = ((σ - 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I by
        push_cast; ring]
  have hint := rr_line_integrable σ h1 h4
  simp only [e] at hint ⊢
  exact rr_integral (σ - 1) (σ - 4) ha hb hint

private lemma FB_decomp (u : ℝ → ℝ) (Mdiff : Differentiable ℂ (Mu u)) (C₃ : ℝ)
    (hM : ∀ σ' : ℝ, |σ'| ≤ 2 → ∀ t : ℝ,
      ‖Mu u ((σ' : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C₃ / (1 + |t|) ^ 3)
    (Δ Y : ℝ) (hY : 0 < Y) (σ : ℝ) (hσ : |σ| ≤ 2) (h1 : 1 / 4 ≤ |σ - 1|)
    (h4 : 1 / 4 ≤ |σ - 4|) :
    ∫ t : ℝ, FB u Δ Y ((σ : ℂ) + (t : ℂ) * Complex.I) =
      (∫ t : ℝ, HH u Δ Y ((σ : ℂ) + (t : ℂ) * Complex.I)) +
        Psi u Δ Y 1 * ∫ t : ℝ, rr ((σ : ℂ) + (t : ℂ) * Complex.I) := by
  have hFB := FB_line_integrable u Mdiff C₃ hM Δ Y hY σ hσ h1
  have hrr := rr_line_integrable σ h1 h4
  have ne1 : ∀ t : ℝ, (σ : ℂ) + (t : ℂ) * Complex.I ≠ 1 := by
    intro t h
    have := congrArg Complex.re h
    simp at this
    have hσe : σ = 1 := by linarith
    rw [hσe, sub_self, abs_zero] at h1; norm_num at h1
  have ne4 : ∀ t : ℝ, (σ : ℂ) + (t : ℂ) * Complex.I ≠ 4 := by
    intro t h
    have := congrArg Complex.re h
    simp at this
    have hσe : σ = 4 := by linarith
    rw [hσe, sub_self, abs_zero] at h4; norm_num at h4
  have hpt : ∀ t : ℝ, FB u Δ Y ((σ : ℂ) + (t : ℂ) * Complex.I) =
      HH u Δ Y ((σ : ℂ) + (t : ℂ) * Complex.I) +
        Psi u Δ Y 1 * rr ((σ : ℂ) + (t : ℂ) * Complex.I) :=
    fun t => FB_eq u Δ Y _ (ne1 t) (ne4 t)
  have hHHint : Integrable (fun t : ℝ => HH u Δ Y ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
    have : (fun t : ℝ => HH u Δ Y ((σ : ℂ) + (t : ℂ) * Complex.I)) =
        fun t : ℝ => FB u Δ Y ((σ : ℂ) + (t : ℂ) * Complex.I) -
          Psi u Δ Y 1 * rr ((σ : ℂ) + (t : ℂ) * Complex.I) :=
      funext fun t => by rw [hpt t]; ring
    rw [this]
    exact hFB.sub (hrr.const_mul _)
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_add hHHint (hrr.const_mul _),
    integral_const_mul]

private lemma FB_jump (hV : VLSStatement) (u : ℝ → ℝ) (Mdiff : Differentiable ℂ (Mu u)) (C₃ : ℝ)
    (hC₃ : 0 ≤ C₃)
    (hM : ∀ σ' : ℝ, |σ'| ≤ 2 → ∀ t : ℝ,
      ‖Mu u ((σ' : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C₃ / (1 + |t|) ^ 3)
    (Δ Y : ℝ) (hY : Real.exp 4 ≤ Y) :
    ∫ t : ℝ, FB u Δ Y (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
      (∫ t : ℝ, FB u Δ Y (((1 / 2 + 1 / Real.log Y : ℝ) : ℂ) + (t : ℂ) * Complex.I)) +
        ((2 * Real.pi : ℝ) : ℂ) * Psi u Δ Y 1 := by
  have hY0 : 0 < Y := lt_of_lt_of_le (Real.exp_pos 4) hY
  have hlog4 : 4 ≤ Real.log Y := by
    have := Real.log_le_log (Real.exp_pos 4) hY
    rwa [Real.log_exp] at this
  have hσ1 : 0 < 1 / Real.log Y := by positivity
  have hσ2 : 1 / Real.log Y ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hlog4
  have d2 := FB_decomp u Mdiff C₃ hM Δ Y hY0 2 (by norm_num [abs_of_pos]) (by norm_num [abs_of_pos])
    (by norm_num [abs_of_neg])
  have d1 := FB_decomp u Mdiff C₃ hM Δ Y hY0 (1 / 2 + 1 / Real.log Y)
    (by rw [abs_of_pos (by linarith)]; linarith)
    (by rw [abs_of_neg (by linarith)]; linarith)
    (by rw [abs_of_neg (by linarith)]; linarith)
  rw [d2, d1, HH_shift hV u Mdiff C₃ hC₃ hM Δ Y hY,
    rr_val 2 (by norm_num [abs_of_pos]) (by norm_num [abs_of_neg]),
    rr_val (1 / 2 + 1 / Real.log Y) (by rw [abs_of_neg (by linarith)]; linarith)
      (by rw [abs_of_neg (by linarith)]; linarith)]
  have v2 : ((if 0 < (2 : ℝ) - 1 then Real.pi else -Real.pi) -
      (if 0 < (2 : ℝ) - 4 then Real.pi else -Real.pi) : ℝ) = 2 * Real.pi := by
    rw [if_pos (by norm_num), if_neg (by norm_num)]; ring
  have v1 : ((if 0 < (1 / 2 + 1 / Real.log Y) - 1 then Real.pi else -Real.pi) -
      (if 0 < (1 / 2 + 1 / Real.log Y) - 4 then Real.pi else -Real.pi) : ℝ) = 0 := by
    rw [if_neg (by linarith), if_neg (by linarith)]; ring
  rw [v2, v1]
  push_cast
  ring

private lemma FB_sigma1_bound (u : ℝ → ℝ) (C₃ : ℝ) (hC₃ : 0 ≤ C₃)
    (hM : ∀ σ' : ℝ, |σ'| ≤ 2 → ∀ t : ℝ,
      ‖Mu u ((σ' : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C₃ / (1 + |t|) ^ 3)
    (Δ Y : ℝ) (hY : Real.exp 4 ≤ Y) :
    ‖∫ t : ℝ, FB u Δ Y (((1 / 2 + 1 / Real.log Y : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      4 * Real.exp 1 * C₃ * J 3 * Real.sqrt Y := by
  have hY0 : 0 < Y := lt_of_lt_of_le (Real.exp_pos 4) hY
  have hlog4 : 4 ≤ Real.log Y := by
    have := Real.log_le_log (Real.exp_pos 4) hY
    rwa [Real.log_exp] at this
  have hσ1 : 0 < 1 / Real.log Y := by positivity
  have hσ2 : 1 / Real.log Y ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hlog4
  have hpt : ∀ t : ℝ, ‖FB u Δ Y (((1 / 2 + 1 / Real.log Y : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (4 * Real.exp 1 * Real.sqrt Y * C₃) * ((1 + |t + Δ|) ^ 3)⁻¹ := by
    intro t
    have := FB_line_bound u C₃ hM Δ Y hY0 (1 / 2 + 1 / Real.log Y) t
      (by rw [abs_of_pos (by linarith)]; linarith)
      (by rw [abs_of_neg (by linarith)]; linarith)
    rw [Ypow Y hY] at this
    calc _ ≤ _ := this
      _ = _ := by rw [div_eq_mul_inv]; ring
  have i3 := (integrable_inv_pow 3 (by norm_num)).comp_add_right Δ
  have eJ3 : ∫ t : ℝ, ((1 + |t + Δ|) ^ 3)⁻¹ = J 3 :=
    integral_add_right_eq_self (fun y : ℝ => ((1 + |y|) ^ 3)⁻¹) Δ
  calc _ ≤ ∫ t : ℝ, (4 * Real.exp 1 * Real.sqrt Y * C₃) * ((1 + |t + Δ|) ^ 3)⁻¹ :=
        norm_integral_le_of_norm_le (i3.const_mul _) (Filter.Eventually.of_forall hpt)
    _ = (4 * Real.exp 1 * Real.sqrt Y * C₃) * J 3 := by rw [integral_const_mul, eJ3]
    _ = _ := by ring

private lemma one_char_apply (n : ℕ) : ((1 : DirichletCharacter ℂ 1) (n : ZMod 1) : ℂ) = 1 := by
  haveI : Subsingleton (ZMod 1) := inferInstanceAs (Subsingleton (Fin 1))
  have h : (n : ZMod 1) = 1 := Subsingleton.elim _ _
  rw [h]
  exact MulChar.map_one _

end S3

private theorem twisted_vonMangoldt_trivial (hH : HelfgottStatement) (hV : VLSStatement)
    (hMP : MPWStatement) (hZ1 : Zeta1LogDerivStatement) (hGRH : ABCarmichael.GRHStatement)
    (u : ℝ → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hsupp : HasCompactSupport u)
    (hpos : tsupport u ⊆ Set.Ioi 0) :
    ∃ C : ℝ, ∀ (Δ Y : ℝ), Real.exp 4 ≤ Y →
      ‖(∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
          ((u ((n : ℝ) / Y) : ℂ) * (((n : ℝ) / Y : ℝ) : ℂ) ^ ((Δ : ℂ) * Complex.I))) -
        (Y : ℂ) * ∫ v in Set.Ioi (0 : ℝ), (u v : ℂ) * ((v : ℂ) ^ ((Δ : ℂ) * Complex.I))‖ ≤
        C * Real.sqrt Y * (Real.log Y) ^ 2 * Real.log (3 * (1 + |Δ|)) := by
  obtain ⟨Mdiff, C₃, hC₃, hM⟩ := S3.mu_facts hMP u hu hsupp hpos
  refine ⟨(1 / (2 * Real.pi)) * (Real.exp 1 * 12 * C₃ * (5 * S3.J 3 + 2 * S3.J 2) +
    4 * Real.exp 1 * C₃ * S3.J 3), ?_⟩
  intro Δ Y hY
  have hY0 : 0 < Y := lt_of_lt_of_le (Real.exp_pos 4) hY
  have hlog4 : 4 ≤ Real.log Y := by
    have := Real.log_le_log (Real.exp_pos 4) hY
    rwa [Real.log_exp] at this
  have hσ1 : 0 < 1 / Real.log Y := by positivity
  have hσ2 : 1 / Real.log Y ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hlog4
  unfold HelfgottStatement at hH
  obtain ⟨-, hsum⟩ := hH 1 (1 : DirichletCharacter ℂ 1) 2 Y (by norm_num) hY0 (S3.fT u Δ)
    (S3.fT_mellinConvergent u hu hsupp hpos Δ _) (S3.vertInt u Mdiff C₃ hM Δ)
    (S3.fT_continuousOn u hu Δ)
  simp only [DirichletCharacter.LFunction_modOne_eq] at hsum
  have hsplit : ∀ t : ℝ, (Y : ℂ) ^ (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
        mellin (S3.fT u Δ) (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
        (-deriv riemannZeta (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
          riemannZeta (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
      S3.FA u Δ Y (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) +
        S3.FB u Δ Y (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
    intro t
    set s : ℂ := ((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I with hs
    have hre : s.re = 2 := by simp [hs]
    have hs1 : s ≠ 1 := by
      intro h; rw [h] at hre; norm_num at hre
    have hg := S3.g_ne hGRH s (by rw [hre]; norm_num)
    have := S3.zeta_logderiv s hs1 hg
    unfold S3.FA S3.FB S3.Psi
    rw [this, div_eq_mul_inv]; ring
  have e1 : ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
      ((u ((n : ℝ) / Y) : ℂ) * (((n : ℝ) / Y : ℝ) : ℂ) ^ ((Δ : ℂ) * Complex.I)) =
      (1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ, (S3.FA u Δ Y (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) +
        S3.FB u Δ Y (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by
    refine (tsum_congr fun n => ?_).trans (hsum.tsum_eq.trans ?_)
    · rw [S3.one_char_apply, one_mul]; rfl
    · congr 1; exact integral_congr_ae (Filter.Eventually.of_forall hsplit)
  have hintA := S3.FA_line_integrable hGRH hZ1 u Mdiff C₃ hC₃ hM Δ Y hY 2 (by linarith) le_rfl
  have hintB := S3.FB_line_integrable u Mdiff C₃ hM Δ Y hY0 2 (by norm_num [abs_of_pos])
    (by norm_num [abs_of_pos])
  have eAB := integral_add hintA hintB
  have hsh := S3.FA_shift hV hGRH hZ1 u Mdiff C₃ hC₃ hM Δ Y hY
  have hj := S3.FB_jump hV u Mdiff C₃ hC₃ hM Δ Y hY
  have hc : S3.Psi u Δ Y 1 = (Y : ℂ) * ∫ v in Set.Ioi (0 : ℝ), (u v : ℂ) * ((v : ℂ) ^ ((Δ : ℂ) * Complex.I)) := by
    unfold S3.Psi
    rw [Complex.cpow_one]
    congr 1
    unfold mellin
    simp [S3.fT]
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have key : ∀ a b c : ℂ, (1 / (2 * Real.pi) : ℝ) • (a + (b + ((2 * Real.pi : ℝ) : ℂ) * c)) - c =
      (1 / (2 * Real.pi) : ℝ) • (a + b) := by
    intro a b c
    rw [Complex.real_smul, Complex.real_smul]
    push_cast
    field_simp
    ring
  have hA := S3.one_le_logA1 Δ
  have hP : 1 ≤ (Real.log Y) ^ 2 * Real.log (3 * (1 + |Δ|)) := by nlinarith
  have bA := S3.FA_line_bound hZ1 u C₃ hC₃ hM Δ Y hY
  have bB := S3.FB_sigma1_bound u C₃ hC₃ hM Δ Y hY
  have hJ3 := S3.J_nonneg 3
  have hJ2 := S3.J_nonneg 2
  have hX : 0 ≤ Real.sqrt Y := Real.sqrt_nonneg _
  have hKB : 0 ≤ 4 * Real.exp 1 * C₃ * S3.J 3 := by positivity
  have hKA : 0 ≤ Real.exp 1 * 12 * C₃ * (5 * S3.J 3 + 2 * S3.J 2) := by positivity
  rw [e1, eAB, hsh, hj, hc, key, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hr : 0 ≤ 1 / (2 * Real.pi) := by positivity
  refine le_trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) hr) ?_
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add bA bB) hr) ?_
  have h1 : (4 * Real.exp 1 * C₃ * S3.J 3) * Real.sqrt Y ≤
      (4 * Real.exp 1 * C₃ * S3.J 3) * Real.sqrt Y *
        ((Real.log Y) ^ 2 * Real.log (3 * (1 + |Δ|))) :=
    le_mul_of_one_le_right (by positivity) hP
  have h2 := mul_le_mul_of_nonneg_left
    (show (Real.exp 1 * 12 * C₃ * (5 * S3.J 3 + 2 * S3.J 2)) * Real.sqrt Y * (Real.log Y) ^ 2 *
        Real.log (3 * (1 + |Δ|)) + 4 * Real.exp 1 * C₃ * S3.J 3 * Real.sqrt Y ≤
      ((Real.exp 1 * 12 * C₃ * (5 * S3.J 3 + 2 * S3.J 2)) + 4 * Real.exp 1 * C₃ * S3.J 3) *
        Real.sqrt Y * (Real.log Y) ^ 2 * Real.log (3 * (1 + |Δ|)) by nlinarith [h1]) hr
  exact h2.trans (le_of_eq (by ring))

private theorem solution_local (hH : HelfgottStatement) (hV : VLSStatement)
    (hMP : MPWStatement) (hZ1 : Zeta1LogDerivStatement) (hGRH : ABCarmichael.GRHStatement)
    (u : ℝ → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hsupp : HasCompactSupport u)
    (hpos : tsupport u ⊆ Set.Ioi 0) :
    ∃ C : ℝ, ∀ (Δ Y : ℝ), Real.exp 4 ≤ Y →
      ‖(∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
          ((u ((n : ℝ) / Y) : ℂ) * (((n : ℝ) / Y : ℝ) : ℂ) ^ ((Δ : ℂ) * Complex.I))) -
        (Y : ℂ) * ∫ v in Set.Ioi (0 : ℝ), (u v : ℂ) * ((v : ℂ) ^ ((Δ : ℂ) * Complex.I))‖ ≤
        C * Real.sqrt Y * (Real.log Y) ^ 2 * Real.log (3 * (1 + |Δ|)) :=
  twisted_vonMangoldt_trivial hH hV hMP hZ1 hGRH u hu hsupp hpos


theorem _root_.P2MRelease.sol_CarmichaelShort_l22_twisted_trivial (hGRH : ABCarmichael.GRHStatement)
    (u : ℝ → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hsupp : HasCompactSupport u)
    (hpos : tsupport u ⊆ Set.Ioi 0) :
    ∃ C : ℝ, ∀ (Δ Y : ℝ), Real.exp 4 ≤ Y →
      ‖(∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
          ((u ((n : ℝ) / Y) : ℂ) * (((n : ℝ) / Y : ℝ) : ℂ) ^ ((Δ : ℂ) * Complex.I))) -
        (Y : ℂ) * ∫ v in Set.Ioi (0 : ℝ), (u v : ℂ) * ((v : ℂ) ^ ((Δ : ℂ) * Complex.I))‖ ≤
        C * Real.sqrt Y * (Real.log Y) ^ 2 * Real.log (3 * (1 + |Δ|)) := by
  exact twisted_vonMangoldt_trivial (by intro q _ χ σ x hσ hx f hf hF hc; exact Helfgott.twisted_prime_LFunction_mellin q χ σ x hσ hx f hf hF hc) (by intro f a b hab hf φ hφ hb ht hbot; exact Zeta23.WeilEF.vertical_line_shift hab hf hφ hb ht hbot) (by intro h hh hhc; exact MellinPaleyWiener.differentiable_and_forall_decay_and_inversion_of_contDiff_of_hasCompactSupport h hh hhc) (by intro σ t h1 h2; exact CarmichaelShort.l22_logDeriv_zeta1_bound hGRH σ t h1 h2) hGRH u hu hsupp hpos
