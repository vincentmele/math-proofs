/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `CarmichaelShort.l22_twisted_nonprincipal`, Prove2Me theorem 6330c698-9573-5c83-9b30-65767ed0495a
  https://prove2.me/theorems/6330c698-9573-5c83-9b30-65767ed0495a
Submission 1e91e07b-65c9-44a6-ac01-ed3201bfb4dc by vincentmele,
  submitted 2026-12-23 06:23 UTC, accepted 2026-12-23 06:24 UTC.
Statement by vincentmele, published 2026-12-23 05:19 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 06:24 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_CarmichaelShort_l22_twisted_nonprincipal`;
  31 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
import Theorems.Thm_Helfgott_twisted_prime_LFunction_mellin
import Theorems.Thm_Zeta23_WeilEF_vertical_line_shift
import Theorems.Thm_MellinPaleyWiener_differentiable_and_forall_decay_and_inversion_of_contDiff_of_hasCompactSupport
import Theorems.Thm_CarmichaelShort_l22_logDeriv_LFunction_bound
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

/-- Step 1 (proved here: `proofs/P187_logDeriv_bound.lean`, `logDeriv_LFunction_bound`, from GRH and three public
platform statements). -/
private def LogDerivBoundStatement : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ (σ t : ℝ), 1 / 2 < σ → σ ≤ 2 →
    ‖logDeriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      12 * Real.log (8 * q * (4 + |t|)) / (σ - 1 / 2) ^ 2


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

end S3

namespace S3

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

private noncomputable def FF (u : ℝ → ℝ) (Δ Y : ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  (Y : ℂ) ^ s * mellin (fT u Δ) s * (-deriv χ.LFunction s / χ.LFunction s)

private lemma FF_diff (hGRH : ABCarmichael.GRHStatement) (u : ℝ → ℝ) (Mdiff : Differentiable ℂ (Mu u))
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (Δ Y : ℝ) (hY : 0 < Y)
    (a : ℝ) (ha : 1 / 2 < a) (s : ℂ) (hs : a ≤ s.re) :
    DifferentiableAt ℂ (FF u Δ Y q χ) s := by
  have hL : Differentiable ℂ χ.LFunction := DirichletCharacter.differentiable_LFunction hχ
  have hne : χ.LFunction s ≠ 0 := hGRH q χ s (by linarith) (by rintro ⟨h1, -⟩; exact hχ h1)
  have hm : (fun s : ℂ => mellin (fT u Δ) s) = fun s => Mu u (s + Δ * Complex.I) :=
    funext fun s => mellin_tw u Δ s
  have hmd : DifferentiableAt ℂ (fun s : ℂ => mellin (fT u Δ) s) s := by
    rw [hm]
    exact (Mdiff _).comp s (differentiableAt_id.add_const _)
  have h1 : DifferentiableAt ℂ (fun s : ℂ => (Y : ℂ) ^ s) s :=
    differentiableAt_id.const_cpow (Or.inl (by exact_mod_cast hY.ne'))
  have h2 : DifferentiableAt ℂ (fun s : ℂ => -deriv χ.LFunction s / χ.LFunction s) s :=
    (hL.deriv s).neg.div (hL s) hne
  exact (h1.mul hmd).mul h2

end S3

namespace S3

private lemma log_bound (q : ℕ) [NeZero q] (Δ t : ℝ) :
    Real.log (8 * q * (4 + |t|)) ≤ 4 * Real.log (3 * q * (1 + |Δ|)) + |t + Δ| := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hd : 0 ≤ |Δ| := abs_nonneg Δ
  have hy : 0 ≤ |t + Δ| := abs_nonneg _
  have ht : |t| ≤ |t + Δ| + |Δ| := by
    have := abs_sub (t + Δ) Δ
    simpa using this
  have h1 : 8 * (q : ℝ) * (4 + |t|) ≤ 8 * q * (4 + |Δ|) * (1 + |t + Δ|) := by
    have : 4 + |t| ≤ (4 + |Δ|) * (1 + |t + Δ|) := by nlinarith
    calc 8 * (q : ℝ) * (4 + |t|) ≤ 8 * q * ((4 + |Δ|) * (1 + |t + Δ|)) := by gcongr
      _ = _ := by ring
  have hpos1 : 0 < 8 * (q : ℝ) * (4 + |Δ|) := by positivity
  have hpos2 : 0 < 8 * (q : ℝ) * (4 + |t|) := by positivity
  have h2 : Real.log (8 * q * (4 + |t|)) ≤ Real.log (8 * q * (4 + |Δ|)) + Real.log (1 + |t + Δ|) := by
    rw [← Real.log_mul hpos1.ne' (by positivity)]
    exact Real.log_le_log hpos2 h1
  have h3 : Real.log (8 * q * (4 + |Δ|)) ≤ 4 * Real.log (3 * q * (1 + |Δ|)) := by
    have hA : 1 ≤ (q : ℝ) * (1 + |Δ|) := by nlinarith
    have h4 : (q : ℝ) * (1 + |Δ|) ≤ ((q : ℝ) * (1 + |Δ|)) ^ 4 := le_self_pow₀ hA (by norm_num)
    have h5 : 8 * (q : ℝ) * (4 + |Δ|) ≤ (3 * q * (1 + |Δ|)) ^ 4 := by
      have : (3 * (q : ℝ) * (1 + |Δ|)) ^ 4 = 81 * ((q : ℝ) * (1 + |Δ|)) ^ 4 := by ring
      rw [this]; nlinarith
    have : 4 * Real.log (3 * q * (1 + |Δ|)) = Real.log ((3 * q * (1 + |Δ|)) ^ 4) := by
      rw [Real.log_pow]; norm_num
    rw [this]
    exact Real.log_le_log hpos1 h5
  have h6 : Real.log (1 + |t + Δ|) ≤ |t + Δ| := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + |t + Δ| by positivity)
    linarith
  linarith

private lemma FF_bound (hLD : LogDerivBoundStatement) (u : ℝ → ℝ) (C₃ : ℝ) (hC₃ : 0 ≤ C₃)
    (hM : ∀ σ' : ℝ, |σ'| ≤ 2 → ∀ t : ℝ,
      ‖Mu u ((σ' : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C₃ / (1 + |t|) ^ 3)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (Δ Y : ℝ)
    (hY : Real.exp 4 ≤ Y) (σ t : ℝ) (h1 : 1 / 2 + 1 / Real.log Y ≤ σ) (h2 : σ ≤ 2) :
    ‖FF u Δ Y q χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      Y ^ σ * (C₃ / (1 + |t + Δ|) ^ 3) * (12 * Real.log (8 * q * (4 + |t|)) * (Real.log Y) ^ 2) := by
  have hY0 : 0 < Y := lt_of_lt_of_le (Real.exp_pos 4) hY
  have hlog4 : 4 ≤ Real.log Y := by
    have := Real.log_le_log (Real.exp_pos 4) hY
    rwa [Real.log_exp] at this
  have hlogpos : 0 < Real.log Y := by linarith
  have hσ : 1 / 2 < σ := by
    have : 0 < 1 / Real.log Y := by positivity
    linarith
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  unfold FF
  rw [norm_mul, norm_mul]
  have e1 : ‖(Y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ = Y ^ σ := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hY0]; simp
  have e2 : ‖mellin (fT u Δ) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C₃ / (1 + |t + Δ|) ^ 3 := by
    rw [mellin_fT_line]
    exact hM σ (abs_le.mpr ⟨by linarith, h2⟩) (t + Δ)
  have h3 := hLD q χ hχ σ t hσ h2
  have e3 : ‖-deriv χ.LFunction ((σ : ℂ) + (t : ℂ) * Complex.I) /
      χ.LFunction ((σ : ℂ) + (t : ℂ) * Complex.I)‖ =
      ‖logDeriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
    rw [logDeriv_apply, neg_div, norm_neg]
  have hX : 0 ≤ Real.log (8 * q * (4 + |t|)) := by
    apply Real.log_nonneg
    have : 0 ≤ |t| := abs_nonneg t
    nlinarith
  have h4 : 12 * Real.log (8 * q * (4 + |t|)) / (σ - 1 / 2) ^ 2 ≤
      12 * Real.log (8 * q * (4 + |t|)) * (Real.log Y) ^ 2 := by
    have hd : 0 < σ - 1 / 2 := by linarith
    have hone : 1 ≤ Real.log Y * (σ - 1 / 2) := by
      have := (div_le_iff₀ hlogpos).mp (show 1 / Real.log Y ≤ σ - 1 / 2 by linarith)
      linarith
    rw [div_le_iff₀ (by positivity)]
    have h5 : 1 ≤ (Real.log Y * (σ - 1 / 2)) ^ 2 := one_le_pow₀ hone
    calc 12 * Real.log (8 * q * (4 + |t|)) = 12 * Real.log (8 * q * (4 + |t|)) * 1 := by ring
      _ ≤ 12 * Real.log (8 * q * (4 + |t|)) * (Real.log Y * (σ - 1 / 2)) ^ 2 := by gcongr
      _ = _ := by ring
  rw [e1]
  refine mul_le_mul (mul_le_mul le_rfl e2 (norm_nonneg _) (by positivity)) ?_ (norm_nonneg _)
    (by positivity)
  rw [e3]
  exact h3.trans h4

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

private lemma FF_major (hLD : LogDerivBoundStatement) (u : ℝ → ℝ) (C₃ : ℝ) (hC₃ : 0 ≤ C₃)
    (hM : ∀ σ' : ℝ, |σ'| ≤ 2 → ∀ t : ℝ,
      ‖Mu u ((σ' : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C₃ / (1 + |t|) ^ 3)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (Δ Y : ℝ)
    (hY : Real.exp 4 ≤ Y) (σ t : ℝ) (h1 : 1 / 2 + 1 / Real.log Y ≤ σ) (h2 : σ ≤ 2) :
    ‖FF u Δ Y q χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      phi0 (Y ^ 2 * C₃ * 12 * (Real.log Y) ^ 2 * (4 * Real.log (3 * q * (1 + |Δ|)) + 1)) Δ t := by
  have hY0 : 0 < Y := lt_of_lt_of_le (Real.exp_pos 4) hY
  have hY1 : 1 ≤ Y := by
    have := Real.add_one_le_exp 4
    linarith
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hb := FF_bound hLD u C₃ hC₃ hM q χ hχ Δ Y hY σ t h1 h2
  have hlb := log_bound q Δ t
  set y := |t + Δ| with hy
  set L₀ := 4 * Real.log (3 * q * (1 + |Δ|)) with hL₀
  have hy0 : 0 ≤ y := abs_nonneg _
  have hL0 : 0 ≤ L₀ := by
    rw [hL₀]
    have : 1 ≤ 3 * (q : ℝ) * (1 + |Δ|) := by
      have : 0 ≤ |Δ| := abs_nonneg Δ
      nlinarith
    have := Real.log_nonneg this
    linarith
  have hYσ : Y ^ σ ≤ Y ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 h2
  have hY2 : Y ^ (2 : ℝ) = Y ^ 2 := by norm_cast
  have hw : 0 < 1 + y := by positivity
  have hkey : ((1 + y) ^ 3)⁻¹ * (L₀ + y) ≤ (L₀ + 1) * ((1 + y) ^ 2)⁻¹ := by
    have hw' : 1 + y ≠ 0 := hw.ne'
    have : (L₀ + 1) * ((1 + y) ^ 2)⁻¹ = ((1 + y) ^ 3)⁻¹ * ((L₀ + 1) * (1 + y)) := by
      field_simp
    rw [this]
    gcongr
    nlinarith [mul_nonneg hL0 hy0]
  have hlogY : 0 ≤ (Real.log Y) ^ 2 := sq_nonneg _
  have hX : Real.log (8 * q * (4 + |t|)) ≤ L₀ + y := hlb
  calc ‖FF u Δ Y q χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ Y ^ σ * (C₃ / (1 + y) ^ 3) * (12 * Real.log (8 * q * (4 + |t|)) * (Real.log Y) ^ 2) := hb
    _ ≤ Y ^ 2 * (C₃ / (1 + y) ^ 3) * (12 * (L₀ + y) * (Real.log Y) ^ 2) := by
        rw [← hY2]
        have hlog0 : 0 ≤ Real.log (8 * q * (4 + |t|)) := by
          apply Real.log_nonneg
          have : 0 ≤ |t| := abs_nonneg t
          nlinarith
        gcongr
    _ = Y ^ 2 * C₃ * 12 * (Real.log Y) ^ 2 * (((1 + y) ^ 3)⁻¹ * (L₀ + y)) := by
        rw [div_eq_mul_inv]; ring
    _ ≤ Y ^ 2 * C₃ * 12 * (Real.log Y) ^ 2 * ((L₀ + 1) * ((1 + y) ^ 2)⁻¹) := by
        gcongr
    _ = _ := by unfold phi0; ring

private lemma shift_step (hV : VLSStatement) (hGRH : ABCarmichael.GRHStatement)
    (hLD : LogDerivBoundStatement) (u : ℝ → ℝ) (Mdiff : Differentiable ℂ (Mu u)) (C₃ : ℝ)
    (hC₃ : 0 ≤ C₃)
    (hM : ∀ σ' : ℝ, |σ'| ≤ 2 → ∀ t : ℝ,
      ‖Mu u ((σ' : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C₃ / (1 + |t|) ^ 3)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (Δ Y : ℝ)
    (hY : Real.exp 4 ≤ Y) :
    ∫ t : ℝ, FF u Δ Y q χ (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
      ∫ t : ℝ, FF u Δ Y q χ (((1 / 2 + 1 / Real.log Y : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
  have hY0 : 0 < Y := lt_of_lt_of_le (Real.exp_pos 4) hY
  have hlog4 : 4 ≤ Real.log Y := by
    have := Real.log_le_log (Real.exp_pos 4) hY
    rwa [Real.log_exp] at this
  have hlogpos : 0 < Real.log Y := by linarith
  have hσ1 : 0 < 1 / Real.log Y := by positivity
  have hσ2 : 1 / Real.log Y ≤ 1 / 4 := by
    apply one_div_le_one_div_of_le (by norm_num) hlog4
  unfold VLSStatement at hV
  refine hV (f := FF u Δ Y q χ) (a := 1 / 2 + 1 / Real.log Y) (b := 2) (by linarith) ?_ ?_ ?_ ?_ ?_
    (φ := phi0 (Y ^ 2 * C₃ * 12 * (Real.log Y) ^ 2 * (4 * Real.log (3 * q * (1 + |Δ|)) + 1)) Δ)
  · intro s hs1 hs2
    exact FF_diff hGRH u Mdiff q χ hχ Δ Y hY0 (1 / 2 + 1 / Real.log Y) (by linarith) s hs1
  · exact ((integrable_inv_pow 2 le_rfl).comp_add_right Δ).const_mul _
  · intro σ t h1 h2
    exact FF_major hLD u C₃ hC₃ hM q χ hχ Δ Y hY σ t h1 h2
  · exact (phi0_tendsto _ _).1
  · exact (phi0_tendsto _ _).2

end S3

namespace S3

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

private lemma one_le_logA (q : ℕ) [NeZero q] (Δ : ℝ) : 1 ≤ Real.log (3 * q * (1 + |Δ|)) := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hd : 0 ≤ |Δ| := abs_nonneg Δ
  have h3 : (3 : ℝ) ≤ 3 * q * (1 + |Δ|) := by nlinarith
  have h1 : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have := Real.log_le_log (by norm_num) h3
  linarith

private lemma line_bound (hLD : LogDerivBoundStatement) (u : ℝ → ℝ) (C₃ : ℝ) (hC₃ : 0 ≤ C₃)
    (hM : ∀ σ' : ℝ, |σ'| ≤ 2 → ∀ t : ℝ,
      ‖Mu u ((σ' : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C₃ / (1 + |t|) ^ 3)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (Δ Y : ℝ)
    (hY : Real.exp 4 ≤ Y) :
    ‖∫ t : ℝ, FF u Δ Y q χ (((1 / 2 + 1 / Real.log Y : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (Real.exp 1 * 12 * C₃ * (4 * J 3 + J 2)) * Real.sqrt Y * (Real.log Y) ^ 2 *
        Real.log (3 * q * (1 + |Δ|)) := by
  have hY0 : 0 < Y := lt_of_lt_of_le (Real.exp_pos 4) hY
  have hlog4 : 4 ≤ Real.log Y := by
    have := Real.log_le_log (Real.exp_pos 4) hY
    rwa [Real.log_exp] at this
  have hσ1 : 0 < 1 / Real.log Y := by positivity
  have hσ2 : 1 / Real.log Y ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hlog4
  have hA := one_le_logA q Δ
  set A := Real.log (3 * q * (1 + |Δ|)) with hAdef
  set K₁ := Real.exp 1 * Real.sqrt Y * C₃ * 12 * (Real.log Y) ^ 2 with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hpt : ∀ t : ℝ, ‖FF u Δ Y q χ (((1 / 2 + 1 / Real.log Y : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      K₁ * ((4 * A) * ((1 + |t + Δ|) ^ 3)⁻¹ + ((1 + |t + Δ|) ^ 2)⁻¹) := by
    intro t
    have hb := FF_bound hLD u C₃ hC₃ hM q χ hχ Δ Y hY (1 / 2 + 1 / Real.log Y) t le_rfl
      (by linarith)
    have hlb := log_bound q Δ t
    rw [Ypow Y hY] at hb
    set y := |t + Δ| with hy
    have hy0 : 0 ≤ y := abs_nonneg _
    have hw : 0 < 1 + y := by positivity
    have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have hlog0 : 0 ≤ Real.log (8 * q * (4 + |t|)) := by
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
          (12 * Real.log (8 * q * (4 + |t|)) * (Real.log Y) ^ 2) := hb
      _ ≤ Real.exp 1 * Real.sqrt Y * (C₃ / (1 + y) ^ 3) *
          (12 * (4 * A + y) * (Real.log Y) ^ 2) := by gcongr
      _ = K₁ * (((1 + y) ^ 3)⁻¹ * (4 * A + y)) := by rw [hK₁, div_eq_mul_inv]; ring
      _ ≤ K₁ * ((4 * A) * ((1 + y) ^ 3)⁻¹ + ((1 + y) ^ 2)⁻¹) := by
          gcongr
          nlinarith [hkey]
  have i3 := (integrable_inv_pow 3 (by norm_num)).comp_add_right Δ
  have i2 := (integrable_inv_pow 2 le_rfl).comp_add_right Δ
  have eJ3 : ∫ t : ℝ, ((1 + |t + Δ|) ^ 3)⁻¹ = J 3 :=
    integral_add_right_eq_self (fun y : ℝ => ((1 + |y|) ^ 3)⁻¹) Δ
  have eJ2 : ∫ t : ℝ, ((1 + |t + Δ|) ^ 2)⁻¹ = J 2 :=
    integral_add_right_eq_self (fun y : ℝ => ((1 + |y|) ^ 2)⁻¹) Δ
  calc _ ≤ ∫ t : ℝ, K₁ * ((4 * A) * ((1 + |t + Δ|) ^ 3)⁻¹ + ((1 + |t + Δ|) ^ 2)⁻¹) :=
        norm_integral_le_of_norm_le ((i3.const_mul (4 * A)).add i2 |>.const_mul K₁)
          (Filter.Eventually.of_forall hpt)
    _ = K₁ * ((4 * A) * J 3 + J 2) := by
        rw [integral_const_mul, integral_add (i3.const_mul _) i2, integral_const_mul, eJ3, eJ2]
    _ ≤ K₁ * ((4 * J 3 + J 2) * A) := by
        gcongr
        nlinarith [J_nonneg 2, J_nonneg 3]
    _ = _ := by rw [hK₁]; ring

end S3

private theorem twisted_vonMangoldt_nonprincipal (hH : HelfgottStatement) (hV : VLSStatement)
    (hMP : MPWStatement) (hLD : LogDerivBoundStatement) (hGRH : ABCarmichael.GRHStatement)
    (u : ℝ → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hsupp : HasCompactSupport u)
    (hpos : tsupport u ⊆ Set.Ioi 0) :
    ∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ (Δ Y : ℝ), Real.exp 4 ≤ Y →
      ‖∑' n : ℕ, χ n * (ArithmeticFunction.vonMangoldt n : ℂ) *
          ((u ((n : ℝ) / Y) : ℂ) * (((n : ℝ) / Y : ℝ) : ℂ) ^ ((Δ : ℂ) * Complex.I))‖ ≤
        C * Real.sqrt Y * (Real.log Y) ^ 2 * Real.log (3 * q * (1 + |Δ|)) := by
  obtain ⟨Mdiff, C₃, hC₃, hM⟩ := S3.mu_facts hMP u hu hsupp hpos
  refine ⟨(1 / (2 * Real.pi)) * (Real.exp 1 * 12 * C₃ * (4 * S3.J 3 + S3.J 2)), ?_⟩
  intro q hq χ hχ Δ Y hY
  have hY0 : 0 < Y := lt_of_lt_of_le (Real.exp_pos 4) hY
  unfold HelfgottStatement at hH
  obtain ⟨-, hsum⟩ := hH q χ 2 Y (by norm_num) hY0 (S3.fT u Δ)
    (S3.fT_mellinConvergent u hu hsupp hpos Δ _) (S3.vertInt u Mdiff C₃ hM Δ)
    (S3.fT_continuousOn u hu Δ)
  have e1 : ∑' n : ℕ, χ n * (ArithmeticFunction.vonMangoldt n : ℂ) *
      ((u ((n : ℝ) / Y) : ℂ) * (((n : ℝ) / Y : ℝ) : ℂ) ^ ((Δ : ℂ) * Complex.I)) =
      (1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ, S3.FF u Δ Y q χ (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) :=
    hsum.tsum_eq
  have e2 := S3.shift_step hV hGRH hLD u Mdiff C₃ hC₃ hM q χ hχ Δ Y hY
  have hlb := S3.line_bound hLD u C₃ hC₃ hM q χ hχ Δ Y hY
  rw [e1, e2, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  calc 1 / (2 * Real.pi) * ‖∫ t : ℝ, S3.FF u Δ Y q χ
        (((1 / 2 + 1 / Real.log Y : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ 1 / (2 * Real.pi) * ((Real.exp 1 * 12 * C₃ * (4 * S3.J 3 + S3.J 2)) * Real.sqrt Y *
          (Real.log Y) ^ 2 * Real.log (3 * q * (1 + |Δ|))) := by gcongr
    _ = _ := by ring

private theorem solution_local (hH : HelfgottStatement) (hV : VLSStatement)
    (hMP : MPWStatement) (hLD : LogDerivBoundStatement) (hGRH : ABCarmichael.GRHStatement)
    (u : ℝ → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hsupp : HasCompactSupport u)
    (hpos : tsupport u ⊆ Set.Ioi 0) :
    ∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ (Δ Y : ℝ), Real.exp 4 ≤ Y →
      ‖∑' n : ℕ, χ n * (ArithmeticFunction.vonMangoldt n : ℂ) *
          ((u ((n : ℝ) / Y) : ℂ) * (((n : ℝ) / Y : ℝ) : ℂ) ^ ((Δ : ℂ) * Complex.I))‖ ≤
        C * Real.sqrt Y * (Real.log Y) ^ 2 * Real.log (3 * q * (1 + |Δ|)) :=
  twisted_vonMangoldt_nonprincipal hH hV hMP hLD hGRH u hu hsupp hpos


theorem _root_.P2MRelease.sol_CarmichaelShort_l22_twisted_nonprincipal (hGRH : ABCarmichael.GRHStatement)
    (u : ℝ → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hsupp : HasCompactSupport u)
    (hpos : tsupport u ⊆ Set.Ioi 0) :
    ∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ (Δ Y : ℝ), Real.exp 4 ≤ Y →
      ‖∑' n : ℕ, χ n * (ArithmeticFunction.vonMangoldt n : ℂ) *
          ((u ((n : ℝ) / Y) : ℂ) * (((n : ℝ) / Y : ℝ) : ℂ) ^ ((Δ : ℂ) * Complex.I))‖ ≤
        C * Real.sqrt Y * (Real.log Y) ^ 2 * Real.log (3 * q * (1 + |Δ|)) := by
  exact twisted_vonMangoldt_nonprincipal (by intro q _ χ σ x hσ hx f hf hF hc; exact Helfgott.twisted_prime_LFunction_mellin q χ σ x hσ hx f hf hF hc) (by intro f a b hab hf φ hφ hb ht hbot; exact Zeta23.WeilEF.vertical_line_shift hab hf hφ hb ht hbot) (by intro h hh hhc; exact MellinPaleyWiener.differentiable_and_forall_decay_and_inversion_of_contDiff_of_hasCompactSupport h hh hhc) (by intro q _ χ hχ σ t h1 h2; exact CarmichaelShort.l22_logDeriv_LFunction_bound hGRH q χ hχ σ t h1 h2) hGRH u hu hsupp hpos
