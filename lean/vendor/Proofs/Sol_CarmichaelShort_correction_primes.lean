/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `CarmichaelShort.correction_primes`, Prove2Me theorem 7039e4f0-59e5-5a88-bfaf-31381db9dcee
  https://prove2.me/theorems/7039e4f0-59e5-5a88-bfaf-31381db9dcee
Submission c6f37dd6-b006-488a-9b60-af28d0924eec by vincentmele,
  submitted 2026-12-23 07:02 UTC, accepted 2026-12-23 07:13 UTC.
Statement by vincentmele, published 2026-12-22 21:24 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 07:13 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_CarmichaelShort_correction_primes`;
  85 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
import Theorems.Thm_CarmichaelShort_few_exceptional_cells
import Theorems.Thm_CarmichaelShort_grh_prime_sum_twisted
set_option autoImplicit false

open Real Filter
open scoped Topology
open CarmichaelShort


namespace CarmichaelShort

private def TwistedStatement : Prop :=
  ∀ (hGRH : ABCarmichael.GRHStatement) (u : ℝ → ℝ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hsupp : HasCompactSupport u) (hpos : tsupport u ⊆ Set.Ioi 0),
    ∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (Δ Y : ℝ), Real.exp 4 ≤ Y →
      ‖(∑' p : Nat.Primes, ((u ((p : ℝ) / Y) * Real.log p : ℝ) : ℂ) * χ ((p : ℕ) : ZMod q) *
            (((p : ℕ) : ℂ) ^ ((Δ : ℂ) * Complex.I))) -
          (if χ = 1 then
              (∫ v in Set.Ioi (0 : ℝ), (u v : ℂ) * ((v : ℂ) ^ ((Δ : ℂ) * Complex.I))) *
                ((Y : ℂ) ^ (1 + (Δ : ℂ) * Complex.I))
            else 0)‖ ≤
        C * Real.sqrt Y * (Real.log Y) ^ 2 * Real.log (3 * q * (1 + |Δ|))

private def FewStatement : Prop :=
  ∀ (hGRH : ABCarmichael.GRHStatement),
    ∃ C₁ U₀ X₀ : ℝ, 1 ≤ C₁ ∧ 0 ≤ U₀ ∧ ∀ X : ℝ, X₀ ≤ X →
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ X / 3 < p ∧ (p : ℝ) ≤ X) →
    ∀ D T η : ℝ, X ≤ D → 0 ≤ T → 0 < η → η ≤ 1 / 3 →
    10 ^ 4 * C₁ * (Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D * (1 + T))) ≤ η ^ 2 * P.card →
    (∀ cells : Finset ((Σ f : ℕ, DirichletCharacter ℂ f) × ℝ),
        (∀ c ∈ cells, IsPrimCond D c.1 ∧ c.2 ∈ exceptionalSet P T η c.1) →
        (∀ c ∈ cells, ∀ c' ∈ cells, c ≠ c' → c.1 = c'.1 → 1 ≤ |c.2 - c'.2|) →
        (cells.card : ℝ) ≤ 3 * (2 + U₀) * X / (η ^ 2 * P.card * Real.log X)) ∧
    (∀ S : Finset (Σ f : ℕ, DirichletCharacter ℂ f),
        (∀ χ ∈ S, IsPrimCond D χ ∧ (exceptionalSet P T η χ).Nonempty) →
        (S.card : ℝ) ≤ 3 * (2 + U₀) * X / (η ^ 2 * P.card * Real.log X)) ∧
    (∀ S : Finset (Σ f : ℕ, DirichletCharacter ℂ f), (∀ χ ∈ S, IsPrimCond D χ) →
        ∑ χ ∈ S, (MeasureTheory.volume (exceptionalSet P T η χ)).toReal ≤
          2 * (3 * (2 + U₀) * X / (η ^ 2 * P.card * Real.log X)))

end CarmichaelShort
namespace CarmichaelShort
namespace T11

private noncomputable def uA (v : ℝ) : ℝ := Real.smoothTransition ((v - 11 / 20) * 20)
private noncomputable def uB (v : ℝ) : ℝ := Real.smoothTransition ((19 / 20 - v) * 20)
private noncomputable def u1 (v : ℝ) : ℝ := uA v * uB v

private lemma one_le_top' : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)

private lemma top_ne_zero' : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by
  exact_mod_cast (by simp : (⊤ : ℕ∞) ≠ 0)

private lemma affA_cd : ContDiff ℝ (⊤ : ℕ∞) (fun v : ℝ => (v - 11 / 20) * 20) := by fun_prop
private lemma affB_cd : ContDiff ℝ (⊤ : ℕ∞) (fun v : ℝ => (19 / 20 - v) * 20) := by fun_prop

private lemma uA_contDiff : ContDiff ℝ (⊤ : ℕ∞) uA :=
  Real.smoothTransition.contDiff.comp affA_cd

private lemma uB_contDiff : ContDiff ℝ (⊤ : ℕ∞) uB :=
  Real.smoothTransition.contDiff.comp affB_cd

private lemma u1_contDiff : ContDiff ℝ (⊤ : ℕ∞) u1 := uA_contDiff.mul uB_contDiff

private lemma uA_diff : Differentiable ℝ uA := uA_contDiff.differentiable top_ne_zero'
private lemma uB_diff : Differentiable ℝ uB := uB_contDiff.differentiable top_ne_zero'
private lemma u1_diff : Differentiable ℝ u1 := u1_contDiff.differentiable top_ne_zero'
private lemma u1_cont : Continuous u1 := u1_contDiff.continuous

private lemma uA_mono : Monotone uA := fun a b h =>
  Real.smoothTransition.monotone (by nlinarith)
private lemma uB_anti : Antitone uB := fun a b h =>
  Real.smoothTransition.monotone (by nlinarith)

private lemma uA_nonneg (v : ℝ) : 0 ≤ uA v := Real.smoothTransition.nonneg _
private lemma uA_le_one (v : ℝ) : uA v ≤ 1 := Real.smoothTransition.le_one _
private lemma uB_nonneg (v : ℝ) : 0 ≤ uB v := Real.smoothTransition.nonneg _
private lemma uB_le_one (v : ℝ) : uB v ≤ 1 := Real.smoothTransition.le_one _

private lemma uA_zero {v : ℝ} (h : v ≤ 11 / 20) : uA v = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith)
private lemma uA_one {v : ℝ} (h : 3 / 5 ≤ v) : uA v = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith)
private lemma uB_zero {v : ℝ} (h : 19 / 20 ≤ v) : uB v = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith)
private lemma uB_one {v : ℝ} (h : v ≤ 9 / 10) : uB v = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith)

private lemma u1_nonneg (v : ℝ) : 0 ≤ u1 v := mul_nonneg (uA_nonneg v) (uB_nonneg v)
private lemma u1_le_one (v : ℝ) : u1 v ≤ 1 := by
  have := uA_le_one v; have := uB_le_one v; have := uA_nonneg v; have := uB_nonneg v
  unfold u1; nlinarith

private lemma u1_eq_one {v : ℝ} (h1 : 3 / 5 ≤ v) (h2 : v ≤ 9 / 10) : u1 v = 1 := by
  unfold u1; rw [uA_one h1, uB_one h2]; norm_num

private lemma u1_zero {v : ℝ} (h : v ≤ 11 / 20 ∨ 19 / 20 ≤ v) : u1 v = 0 := by
  unfold u1
  rcases h with h | h
  · rw [uA_zero h]; simp
  · rw [uB_zero h]; simp

private lemma u1_ne_zero {v : ℝ} (h : u1 v ≠ 0) : 11 / 20 < v ∧ v < 19 / 20 := by
  by_contra hc
  apply h
  apply u1_zero
  by_cases h1 : v ≤ 11 / 20
  · exact Or.inl h1
  · right; by_contra h2; exact hc ⟨by linarith, by linarith⟩

private lemma u1_tsupport : tsupport u1 ⊆ Set.Icc (11 / 20 : ℝ) (19 / 20) := by
  apply closure_minimal _ isClosed_Icc
  intro v hv
  have := u1_ne_zero hv
  exact ⟨this.1.le, this.2.le⟩

private lemma u1_cs : HasCompactSupport u1 :=
  (isCompact_Icc : IsCompact (Set.Icc (11 / 20 : ℝ) (19 / 20))).of_isClosed_subset
    (isClosed_tsupport u1) u1_tsupport

private lemma u1_tsupport_pos : tsupport u1 ⊆ Set.Ioi (0 : ℝ) := fun v hv => by
  have := u1_tsupport hv
  exact lt_of_lt_of_le (by norm_num) this.1

private lemma integral_u1_ge : (3 / 10 : ℝ) ≤ ∫ v in Set.Ioi (0 : ℝ), u1 v := by
  have hint : MeasureTheory.IntegrableOn u1 (Set.Ioi (0 : ℝ)) :=
    (u1_cont.integrable_of_hasCompactSupport u1_cs).integrableOn
  have h1 : ∫ v in Set.Ioc (3 / 5 : ℝ) (9 / 10), u1 v ≤ ∫ v in Set.Ioi (0 : ℝ), u1 v := by
    apply MeasureTheory.setIntegral_mono_set hint
    · exact Filter.Eventually.of_forall (fun v => u1_nonneg v)
    · apply Filter.Eventually.of_forall
      intro v hv
      exact lt_trans (by norm_num) hv.1
  have h2 : ∫ v in Set.Ioc (3 / 5 : ℝ) (9 / 10), u1 v = 3 / 10 := by
    have : ∫ v in Set.Ioc (3 / 5 : ℝ) (9 / 10), u1 v = ∫ v in Set.Ioc (3 / 5 : ℝ) (9 / 10), (1 : ℝ) :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
        (fun v hv => u1_eq_one hv.1.le hv.2)
    rw [this]
    simp
    norm_num
  linarith

end T11
end CarmichaelShort
namespace CarmichaelShort
namespace T11

private lemma intervalIntegrable_deriv_u1_part (f : ℝ → ℝ) (hf : Continuous f) (a b : ℝ) :
    IntervalIntegrable f MeasureTheory.volume a b := hf.intervalIntegrable a b

private lemma deriv_uA_nonneg (y : ℝ) : 0 ≤ deriv uA y := uA_mono.deriv_nonneg
private lemma deriv_uB_nonpos (y : ℝ) : deriv uB y ≤ 0 := uB_anti.deriv_nonpos

private lemma deriv_uA_cont : Continuous (deriv uA) := uA_contDiff.continuous_deriv one_le_top'
private lemma deriv_uB_cont : Continuous (deriv uB) := uB_contDiff.continuous_deriv one_le_top'
private lemma deriv_u1_cont : Continuous (deriv u1) := u1_contDiff.continuous_deriv one_le_top'

private lemma abs_deriv_u1_le (y : ℝ) : |deriv u1 y| ≤ deriv uA y - deriv uB y := by
  have h : deriv u1 y = deriv uA y * uB y + uA y * deriv uB y := by
    unfold u1
    exact deriv_mul (uA_diff y) (uB_diff y)
  have h1 := deriv_uA_nonneg y
  have h2 := deriv_uB_nonpos y
  have h3 := uA_nonneg y
  have h4 := uA_le_one y
  have h5 := uB_nonneg y
  have h6 := uB_le_one y
  rw [h, abs_le]
  constructor <;> nlinarith [mul_nonneg h1 h5, mul_nonneg h1 (sub_nonneg.2 h6),
    mul_nonneg h3 (neg_nonneg.2 h2), mul_nonneg (sub_nonneg.2 h4) (neg_nonneg.2 h2)]

private lemma integral_deriv_uA : ∫ y in (1 / 2 : ℝ)..1, deriv uA y = 1 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => (uA_diff y).hasDerivAt)
    (deriv_uA_cont.intervalIntegrable _ _)]
  rw [uA_one (by norm_num), uA_zero (by norm_num)]; norm_num

private lemma integral_deriv_uB : ∫ y in (1 / 2 : ℝ)..1, deriv uB y = -1 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => (uB_diff y).hasDerivAt)
    (deriv_uB_cont.intervalIntegrable _ _)]
  rw [uB_zero (by norm_num), uB_one (by norm_num)]; norm_num

private lemma mellin_u1_bound (ω : ℝ) :
    ‖∫ v in Set.Ioi (0 : ℝ), (u1 v : ℂ) * (v : ℂ) ^ ((ω : ℂ) * Complex.I)‖ ≤
      2 / ‖(1 : ℂ) + (ω : ℂ) * Complex.I‖ := by
  set r : ℂ := (ω : ℂ) * Complex.I with hr
  have hre : (r + 1).re = 1 := by simp [hr]
  have hr1 : r + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; rw [hre] at this; simp at this
  have hrne : r ≠ -1 := by
    intro h; apply hr1; rw [h]; ring
  have hnorm : 0 < ‖(1 : ℂ) + (ω : ℂ) * Complex.I‖ := by
    rw [add_comm]; exact norm_pos_iff.2 hr1
  -- step 1: reduce to [1/2, 1]
  have h1 : ∫ v in Set.Ioi (0 : ℝ), (u1 v : ℂ) * (v : ℂ) ^ r =
      ∫ v in (1 / 2 : ℝ)..1, (u1 v : ℂ) * (v : ℂ) ^ r := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    apply MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    · intro x hx; exact lt_trans (by norm_num) hx.1
    · intro x hx
      have hx1 : x ≤ 1 / 2 ∨ 1 < x := by
        by_contra hc; push Not at hc; exact hx.2 ⟨hc.1, hc.2⟩
      have : u1 x = 0 := by
        apply u1_zero; rcases hx1 with h | h
        · left; linarith
        · right; linarith
      simp [this]
  -- step 2: antiderivative
  set g : ℝ → ℂ := fun y => (y : ℂ) ^ (r + 1) / (r + 1) with hg
  have hgd : ∀ y : ℝ, y ≠ 0 → HasDerivAt g ((y : ℂ) ^ r) y := fun y hy =>
    hasDerivAt_ofReal_cpow_const' hy hrne
  have hpos : ∀ y ∈ Set.uIcc (1 / 2 : ℝ) 1, 0 < y := by
    intro y hy
    rw [Set.uIcc_of_le (by norm_num)] at hy
    exact lt_of_lt_of_le (by norm_num) hy.1
  have hF : ∀ y ∈ Set.uIcc (1 / 2 : ℝ) 1,
      HasDerivAt (fun y : ℝ => (u1 y : ℂ) * g y)
        ((deriv u1 y : ℝ) * g y + (u1 y : ℂ) * (y : ℂ) ^ r) y := by
    intro y hy
    exact ((u1_diff y).hasDerivAt.ofReal_comp).mul (hgd y (hpos y hy).ne')
  have hcg : ∀ y ∈ Set.uIcc (1 / 2 : ℝ) 1, ContinuousAt g y := fun y hy =>
    (hgd y (hpos y hy).ne').continuousAt
  have hcp : ∀ y ∈ Set.uIcc (1 / 2 : ℝ) 1, ContinuousAt (fun y : ℝ => (y : ℂ) ^ r) y :=
    fun y hy => Complex.continuousAt_ofReal_cpow_const y r (Or.inr (hpos y hy).ne')
  have hcu : Continuous (fun y : ℝ => (u1 y : ℂ)) := Complex.continuous_ofReal.comp u1_cont
  have hcd : Continuous (fun y : ℝ => ((deriv u1 y : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp deriv_u1_cont
  have hintA : IntervalIntegrable (fun y : ℝ => ((deriv u1 y : ℝ) : ℂ) * g y)
      MeasureTheory.volume (1 / 2) 1 := by
    apply ContinuousOn.intervalIntegrable
    intro y hy
    exact (hcd.continuousAt.mul (hcg y hy)).continuousWithinAt
  have hintB : IntervalIntegrable (fun y : ℝ => (u1 y : ℂ) * (y : ℂ) ^ r)
      MeasureTheory.volume (1 / 2) 1 := by
    apply ContinuousOn.intervalIntegrable
    intro y hy
    exact (hcu.continuousAt.mul (hcp y hy)).continuousWithinAt
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hintA.add hintB)
  rw [intervalIntegral.integral_add hintA hintB] at hI
  have hz : (u1 1 : ℂ) * g 1 - (u1 (1 / 2) : ℂ) * g (1 / 2) = 0 := by
    rw [u1_zero (Or.inr (by norm_num)), u1_zero (Or.inl (by norm_num))]; simp
  have hB : ∫ v in (1 / 2 : ℝ)..1, (u1 v : ℂ) * (v : ℂ) ^ r =
      -∫ v in (1 / 2 : ℝ)..1, ((deriv u1 v : ℝ) : ℂ) * g v := by
    have : (∫ v in (1 / 2 : ℝ)..1, ((deriv u1 v : ℝ) : ℂ) * g v) +
        (∫ v in (1 / 2 : ℝ)..1, (u1 v : ℂ) * (v : ℂ) ^ r) = 0 := by
      rw [hI]; exact hz
    exact eq_neg_of_add_eq_zero_right this
  rw [h1, hB, norm_neg]
  refine le_trans (intervalIntegral.norm_integral_le_integral_norm (by norm_num)) ?_
  have hnrm : ∀ y ∈ Set.Icc (1 / 2 : ℝ) 1, ‖((deriv u1 y : ℝ) : ℂ) * g y‖ ≤
      (deriv uA y - deriv uB y) / ‖(1 : ℂ) + (ω : ℂ) * Complex.I‖ := by
    intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le (by norm_num) hy.1
    have e1 : ‖g y‖ = y / ‖(1 : ℂ) + (ω : ℂ) * Complex.I‖ := by
      simp only [hg, norm_div]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy0, hre, Real.rpow_one, add_comm r 1]
    rw [norm_mul, e1, Complex.norm_real, Real.norm_eq_abs]
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hnorm.le
    have := abs_deriv_u1_le y
    have h3 : deriv uA y - deriv uB y ≥ 0 := by
      have := deriv_uA_nonneg y; have := deriv_uB_nonpos y; linarith
    nlinarith [abs_nonneg (deriv u1 y), hy.2]
  calc ∫ y in (1 / 2 : ℝ)..1, ‖((deriv u1 y : ℝ) : ℂ) * g y‖
      ≤ ∫ y in (1 / 2 : ℝ)..1, (deriv uA y - deriv uB y) / ‖(1 : ℂ) + (ω : ℂ) * Complex.I‖ := by
        apply intervalIntegral.integral_mono_on (by norm_num) hintA.norm
        · exact ((deriv_uA_cont.sub deriv_uB_cont).div_const _).intervalIntegrable _ _
        · intro y hy; exact hnrm y hy
    _ = 2 / ‖(1 : ℂ) + (ω : ℂ) * Complex.I‖ := by
        rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
          (deriv_uA_cont.intervalIntegrable _ _) (deriv_uB_cont.intervalIntegrable _ _),
          integral_deriv_uA, integral_deriv_uB]
        norm_num

end T11
end CarmichaelShort
namespace CarmichaelShort
namespace T11

/-- product weight of a tuple -/
private noncomputable def tw {k : ℕ} (p : ℕ → ℝ) (t : Fin k → ℕ) : ℝ := ∏ j, p (t j)

private lemma tw_nonneg {k : ℕ} (A : Finset ℕ) (p : ℕ → ℝ) (hp0 : ∀ q ∈ A, 0 ≤ p q)
    (t : Fin k → ℕ) (ht : t ∈ Fintype.piFinset (fun _ : Fin k => A)) : 0 ≤ tw p t :=
  Finset.prod_nonneg (fun j _ => hp0 _ ((Fintype.mem_piFinset.1 ht) j))

private lemma sum_tw_mul_prod_gen {k : ℕ} (A : Finset ℕ) (p : ℕ → ℝ) (g : Fin k → ℕ → ℝ) :
    ∑ t ∈ Fintype.piFinset (fun _ : Fin k => A), tw p t * ∏ j, g j (t j) =
      ∏ j : Fin k, ∑ q ∈ A, p q * g j q := by
  have : ∀ t : Fin k → ℕ, tw p t * ∏ j, g j (t j) = ∏ j : Fin k, (p (t j) * g j (t j)) :=
    fun t => by unfold tw; rw [Finset.prod_mul_distrib]
  simp_rw [this]
  exact (Finset.prod_univ_sum (fun _ : Fin k => A) (fun j q => p q * g j q)).symm

private lemma sum_tw_mul_prod {k : ℕ} (A : Finset ℕ) (p a : ℕ → ℝ) :
    ∑ t ∈ Fintype.piFinset (fun _ : Fin k => A), tw p t * ∏ j, a (t j) =
      (∑ q ∈ A, p q * a q) ^ k := by
  have := sum_tw_mul_prod_gen (k := k) A p (fun _ q => a q)
  rw [this]
  simp

private lemma sum_tw {k : ℕ} (A : Finset ℕ) (p : ℕ → ℝ) (hp1 : ∑ q ∈ A, p q = 1) :
    ∑ t ∈ Fintype.piFinset (fun _ : Fin k => A), tw p t = 1 := by
  have := sum_tw_mul_prod (k := k) A p (fun _ => 1)
  simpa [hp1] using this

private lemma mass_pair {k : ℕ} (A : Finset ℕ) (p : ℕ → ℝ) (M : ℝ) (hp0 : ∀ q ∈ A, 0 ≤ p q)
    (hp1 : ∑ q ∈ A, p q = 1) (hpM : ∀ q ∈ A, p q ≤ M) (i j : Fin k) (hij : i ≠ j) :
    ∑ t ∈ Fintype.piFinset (fun _ : Fin k => A), tw p t * (if t i = t j then (1 : ℝ) else 0) ≤ M := by
  classical
  have h1 : ∀ t ∈ Fintype.piFinset (fun _ : Fin k => A),
      (if t i = t j then (1 : ℝ) else 0) ≤
        ∑ a ∈ A, ∏ l : Fin k, (if l = i ∨ l = j then (if t l = a then (1 : ℝ) else 0) else 1) := by
    intro t ht
    have hti : t i ∈ A := (Fintype.mem_piFinset.1 ht) i
    split_ifs with h
    · have hone : ∏ l : Fin k, (if l = i ∨ l = j then (if t l = t i then (1 : ℝ) else 0) else 1) = 1 := by
        apply Finset.prod_eq_one
        intro l _
        by_cases hl : l = i ∨ l = j
        · rw [if_pos hl]
          rcases hl with hl | hl
          · rw [hl]; simp
          · rw [hl, if_pos h.symm]
        · rw [if_neg hl]
      have := Finset.single_le_sum
        (f := fun a => ∏ l : Fin k, (if l = i ∨ l = j then (if t l = a then (1 : ℝ) else 0) else 1))
        (fun a _ => Finset.prod_nonneg (fun l _ => by split_ifs <;> norm_num)) hti
      simpa [hone] using this
    · exact Finset.sum_nonneg (fun a _ => Finset.prod_nonneg (fun l _ => by split_ifs <;> norm_num))
  have h2 : ∑ t ∈ Fintype.piFinset (fun _ : Fin k => A), tw p t * (if t i = t j then (1 : ℝ) else 0) ≤
      ∑ t ∈ Fintype.piFinset (fun _ : Fin k => A), tw p t *
        ∑ a ∈ A, ∏ l : Fin k, (if l = i ∨ l = j then (if t l = a then (1 : ℝ) else 0) else 1) := by
    apply Finset.sum_le_sum
    intro t ht
    exact mul_le_mul_of_nonneg_left (h1 t ht) (tw_nonneg A p hp0 t ht)
  refine le_trans h2 ?_
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have h3 : ∀ a ∈ A, ∑ t ∈ Fintype.piFinset (fun _ : Fin k => A), tw p t *
      ∏ l : Fin k, (if l = i ∨ l = j then (if t l = a then (1 : ℝ) else 0) else 1) ≤ M * p a := by
    intro a ha
    have key := sum_tw_mul_prod_gen (k := k) A p
      (fun l q => if l = i ∨ l = j then (if q = a then (1 : ℝ) else 0) else 1)
    rw [key]
    have e : ∀ l : Fin k, ∑ q ∈ A, p q * (if l = i ∨ l = j then (if q = a then (1 : ℝ) else 0) else 1)
        = if l = i ∨ l = j then p a else 1 := by
      intro l
      by_cases hl : l = i ∨ l = j
      · simp [hl, ha]
      · simp [hl, hp1]
    simp_rw [e]
    rw [Finset.prod_eq_mul i j hij]
    · simp
      have := hpM a ha
      have := hp0 a ha
      nlinarith
    · intro c _ hc
      rw [if_neg]
      push Not; exact hc
    · simp
    · simp
  calc _ ≤ ∑ a ∈ A, M * p a := Finset.sum_le_sum h3
    _ = M := by rw [← Finset.mul_sum, hp1, mul_one]

private lemma mass_Q0 {k : ℕ} (A Q₀ : Finset ℕ) (p : ℕ → ℝ) (M : ℝ) (hp0 : ∀ q ∈ A, 0 ≤ p q)
    (hp1 : ∑ q ∈ A, p q = 1) (hpM : ∀ q ∈ A, p q ≤ M) (hM0 : 0 ≤ M) (j : Fin k) :
    ∑ t ∈ Fintype.piFinset (fun _ : Fin k => A), tw p t * (if t j ∈ Q₀ then (1 : ℝ) else 0)
      ≤ Q₀.card * M := by
  classical
  have h1 : ∀ t : Fin k → ℕ, (if t j ∈ Q₀ then (1 : ℝ) else 0) =
      ∏ l : Fin k, (if l = j then (if t l ∈ Q₀ then (1 : ℝ) else 0) else 1) := by
    intro t
    rw [Finset.prod_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  have e1 : ∀ t : Fin k → ℕ, tw p t * (if t j ∈ Q₀ then (1 : ℝ) else 0) =
      tw p t * ∏ l : Fin k, (if l = j then (if t l ∈ Q₀ then (1 : ℝ) else 0) else 1) := by
    intro t; rw [← h1 t]
  simp_rw [e1]
  have key := sum_tw_mul_prod_gen (k := k) A p
    (fun l q => if l = j then (if q ∈ Q₀ then (1 : ℝ) else 0) else 1)
  rw [key]
  have e : ∀ l : Fin k, ∑ q ∈ A, p q * (if l = j then (if q ∈ Q₀ then (1 : ℝ) else 0) else 1)
      = if l = j then ∑ q ∈ A, p q * (if q ∈ Q₀ then (1 : ℝ) else 0) else 1 := by
    intro l
    by_cases hl : l = j
    · simp [hl]
    · simp [hl, hp1]
  simp_rw [e]
  rw [Finset.prod_eq_single j]
  · simp only [if_true]
    calc ∑ q ∈ A, p q * (if q ∈ Q₀ then (1 : ℝ) else 0)
        = ∑ q ∈ A.filter (fun q => q ∈ Q₀), p q := by
          rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro q _; split_ifs <;> simp
      _ ≤ ∑ q ∈ A.filter (fun q => q ∈ Q₀), M := Finset.sum_le_sum (fun q hq => hpM q (Finset.mem_filter.1 hq).1)
      _ = (A.filter (fun q => q ∈ Q₀)).card * M := by simp
      _ ≤ Q₀.card * M := by
          apply mul_le_mul_of_nonneg_right _ hM0
          exact_mod_cast Finset.card_le_card (fun x hx => (Finset.mem_filter.1 hx).2)
  · intro b _ hb; simp [hb]
  · simp

private lemma bad_mass {k : ℕ} (A Q₀ : Finset ℕ) (p : ℕ → ℝ) (M : ℝ) (hp0 : ∀ q ∈ A, 0 ≤ p q)
    (hp1 : ∑ q ∈ A, p q = 1) (hpM : ∀ q ∈ A, p q ≤ M) (hM0 : 0 ≤ M) :
    ∑ t ∈ Fintype.piFinset (fun _ : Fin k => A), tw p t *
      (if (Function.Injective t ∧ ∀ j, t j ∉ Q₀) then (0 : ℝ) else 1)
      ≤ k * (k + Q₀.card) * M := by
  classical
  have h1 : ∀ t : Fin k → ℕ, (if (Function.Injective t ∧ ∀ j, t j ∉ Q₀) then (0 : ℝ) else 1) ≤
      ∑ x ∈ (Finset.univ : Finset (Fin k)).offDiag, (if t x.1 = t x.2 then (1 : ℝ) else 0) +
      ∑ j : Fin k, (if t j ∈ Q₀ then (1 : ℝ) else 0) := by
    intro t
    have hA : 0 ≤ ∑ x ∈ (Finset.univ : Finset (Fin k)).offDiag, (if t x.1 = t x.2 then (1 : ℝ) else 0) :=
      Finset.sum_nonneg (fun x _ => by split_ifs <;> norm_num)
    have hB : 0 ≤ ∑ j : Fin k, (if t j ∈ Q₀ then (1 : ℝ) else 0) :=
      Finset.sum_nonneg (fun x _ => by split_ifs <;> norm_num)
    split_ifs with h
    · linarith
    · rw [not_and_or] at h
      rcases h with h | h
      · rw [Function.Injective] at h
        push Not at h
        obtain ⟨a, b, hab, hne⟩ := h
        have hmem : (a, b) ∈ (Finset.univ : Finset (Fin k)).offDiag := by simp [hne]
        have := Finset.single_le_sum (f := fun x : Fin k × Fin k => (if t x.1 = t x.2 then (1 : ℝ) else 0))
          (fun x _ => by split_ifs <;> norm_num) hmem
        simp only [hab, if_true] at this
        linarith
      · push Not at h
        obtain ⟨j, hj⟩ := h
        have := Finset.single_le_sum (f := fun j : Fin k => (if t j ∈ Q₀ then (1 : ℝ) else 0))
          (fun x _ => by split_ifs <;> norm_num) (Finset.mem_univ j)
        simp only [hj, if_true] at this
        linarith
  have h2 : ∑ t ∈ Fintype.piFinset (fun _ : Fin k => A), tw p t *
      (if (Function.Injective t ∧ ∀ j, t j ∉ Q₀) then (0 : ℝ) else 1) ≤
      ∑ t ∈ Fintype.piFinset (fun _ : Fin k => A), tw p t *
      (∑ x ∈ (Finset.univ : Finset (Fin k)).offDiag, (if t x.1 = t x.2 then (1 : ℝ) else 0) +
      ∑ j : Fin k, (if t j ∈ Q₀ then (1 : ℝ) else 0)) := by
    apply Finset.sum_le_sum
    intro t ht
    exact mul_le_mul_of_nonneg_left (h1 t) (tw_nonneg A p hp0 t ht)
  refine le_trans h2 ?_
  simp_rw [mul_add, Finset.mul_sum]
  rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_comm (s := Fintype.piFinset (fun _ : Fin k => A))]
  have hp : ∑ x ∈ (Finset.univ : Finset (Fin k)).offDiag, ∑ t ∈ Fintype.piFinset (fun _ : Fin k => A),
        tw p t * (if t x.1 = t x.2 then (1 : ℝ) else 0) ≤
      ∑ x ∈ (Finset.univ : Finset (Fin k)).offDiag, M := by
    apply Finset.sum_le_sum
    intro x hx
    exact mass_pair A p M hp0 hp1 hpM x.1 x.2 (Finset.mem_offDiag.1 hx).2.2
  have hq : ∑ j : Fin k, ∑ t ∈ Fintype.piFinset (fun _ : Fin k => A),
        tw p t * (if t j ∈ Q₀ then (1 : ℝ) else 0) ≤ ∑ j : Fin k, (Q₀.card * M) := by
    apply Finset.sum_le_sum
    intro j _
    exact mass_Q0 A Q₀ p M hp0 hp1 hpM hM0 j
  have hc : (((Finset.univ : Finset (Fin k)).offDiag.card : ℕ) : ℝ) ≤ (k : ℝ) * k := by
    rw [Finset.offDiag_card]
    simp only [Finset.card_univ, Fintype.card_fin]
    have : k * k - k ≤ k * k := Nat.sub_le _ _
    exact_mod_cast this
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hp hq
  calc _ ≤ _ := add_le_add hp hq
    _ = (((Finset.univ : Finset (Fin k)).offDiag.card : ℕ) : ℝ) * M + k * (Q₀.card * M) := by
      simp [Finset.card_univ]
    _ ≤ k * k * M + k * (Q₀.card * M) := by nlinarith
    _ = (k * k + k * Q₀.card) * M := by ring

end T11
end CarmichaelShort
namespace CarmichaelShort
namespace T11

open Classical in
private noncomputable def Qset (X : ℝ) : Finset ℕ :=
  (Finset.range (⌈X⌉₊ + 1)).filter
    (fun q : ℕ => q.Prime ∧ 0.55 * X < (q : ℝ) ∧ (q : ℝ) < 0.95 * X)

private lemma mem_Qset {X : ℝ} (hX : 0 ≤ X) {q : ℕ} :
    q ∈ Qset X ↔ q.Prime ∧ 0.55 * X < (q : ℝ) ∧ (q : ℝ) < 0.95 * X := by
  unfold Qset
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    have h1 : (q : ℝ) < (⌈X⌉₊ : ℝ) + 1 := by
      have := Nat.le_ceil X
      linarith [h.2.2]
    exact_mod_cast h1

private noncomputable def wt (X : ℝ) (q : ℕ) : ℝ := u1 ((q : ℝ) / X) * Real.log q

private noncomputable def Wsum (X : ℝ) : ℝ := ∑ q ∈ Qset X, wt X q

private noncomputable def wsumC (X : ℝ) (χ : Σ f : ℕ, DirichletCharacter ℂ f) (ω : ℝ) : ℂ :=
  ∑ q ∈ Qset X, ((wt X q : ℝ) : ℂ) *
    (χ.2 (q : ZMod χ.1) * (((q : ℕ) : ℂ) ^ ((ω : ℂ) * Complex.I)))

private lemma wt_nonneg {X : ℝ} (hX : 0 ≤ X) {q : ℕ} (hq : q ∈ Qset X) : 0 ≤ wt X q := by
  have hp := ((mem_Qset hX).1 hq).1
  unfold wt
  exact mul_nonneg (u1_nonneg _) (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))

private lemma wt_le_log {X : ℝ} (hX : 0 ≤ X) {q : ℕ} (hq : q ∈ Qset X) : wt X q ≤ Real.log X := by
  have h := (mem_Qset hX).1 hq
  have hp := h.1
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hp.one_lt.le
  unfold wt
  have hlog : 0 ≤ Real.log q := Real.log_nonneg hq1
  have h1 : Real.log (q : ℝ) ≤ Real.log X :=
    Real.log_le_log (by linarith) (by linarith [h.2.2])
  calc u1 ((q : ℝ) / X) * Real.log q ≤ 1 * Real.log q :=
        mul_le_mul_of_nonneg_right (u1_le_one _) hlog
    _ ≤ Real.log X := by linarith

private lemma tsum_primes_eq {Y : ℝ} (hY : 0 < Y) (F : ℕ → ℂ) :
    ∑' p : Nat.Primes, (((u1 ((p : ℝ) / Y) * Real.log p : ℝ) : ℂ) * F (p : ℕ)) =
      ∑ q ∈ Qset Y, ((wt Y q : ℝ) : ℂ) * F q := by
  classical
  have hs : ∀ p : Nat.Primes, p ∉ (Qset Y).subtype Nat.Prime →
      (((u1 ((p : ℝ) / Y) * Real.log p : ℝ) : ℂ) * F (p : ℕ)) = 0 := by
    intro p hp
    have hn : u1 ((p : ℝ) / Y) = 0 := by
      by_contra hne
      have := u1_ne_zero hne
      have hmem : (p : ℕ) ∈ Qset Y := by
        rw [mem_Qset hY.le]
        refine ⟨p.2, ?_, ?_⟩
        · have := this.1; rw [lt_div_iff₀ hY] at this; linarith
        · have := this.2; rw [div_lt_iff₀ hY] at this; linarith
      exact hp (Finset.mem_subtype.2 hmem)
    simp [hn]
  rw [tsum_eq_sum hs]
  have e : ((Qset Y).subtype Nat.Prime).map (Function.Embedding.subtype Nat.Prime) = Qset Y := by
    rw [Finset.subtype_map]
    apply Finset.filter_true_of_mem
    intro q hq; exact ((mem_Qset hY.le).1 hq).1
  calc _ = ∑ q ∈ ((Qset Y).subtype Nat.Prime).map (Function.Embedding.subtype Nat.Prime),
        ((wt Y q : ℝ) : ℂ) * F q := by
        rw [Finset.sum_map]; rfl
    _ = _ := by rw [e]

private theorem twisted_finite (hTw : TwistedStatement) (hGRH : ABCarmichael.GRHStatement) :
    ∃ Cu : ℝ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (Δ Y : ℝ), Real.exp 4 ≤ Y →
      ‖(∑ r ∈ Qset Y, ((wt Y r : ℝ) : ℂ) * (χ (r : ZMod q) * (((r : ℕ) : ℂ) ^ ((Δ : ℂ) * Complex.I)))) -
          (if χ = 1 then
              (∫ v in Set.Ioi (0 : ℝ), (u1 v : ℂ) * ((v : ℂ) ^ ((Δ : ℂ) * Complex.I))) *
                ((Y : ℂ) ^ (1 + (Δ : ℂ) * Complex.I))
            else 0)‖ ≤
        Cu * Real.sqrt Y * (Real.log Y) ^ 2 * Real.log (3 * q * (1 + |Δ|)) := by
  obtain ⟨C, hC⟩ := hTw hGRH u1 u1_contDiff u1_cs u1_tsupport_pos
  refine ⟨C, fun q _ χ Δ Y hY => ?_⟩
  have h := hC q χ Δ Y hY
  have hYpos : 0 < Y := lt_of_lt_of_le (Real.exp_pos 4) hY
  have e : ∑' p : Nat.Primes, ((u1 ((p : ℝ) / Y) * Real.log p : ℝ) : ℂ) * χ ((p : ℕ) : ZMod q) *
            (((p : ℕ) : ℂ) ^ ((Δ : ℂ) * Complex.I)) =
      ∑ r ∈ Qset Y, ((wt Y r : ℝ) : ℂ) * (χ (r : ZMod q) * (((r : ℕ) : ℂ) ^ ((Δ : ℂ) * Complex.I))) := by
    rw [← tsum_primes_eq hYpos (fun n => χ (n : ZMod q) * (((n : ℕ) : ℂ) ^ ((Δ : ℂ) * Complex.I)))]
    exact tsum_congr (fun p => mul_assoc _ _ _)
  rw [e] at h
  exact h

private lemma wsum_small {Cu : ℝ}
    (hC : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (Δ Y : ℝ), Real.exp 4 ≤ Y →
      ‖(∑ r ∈ Qset Y, ((wt Y r : ℝ) : ℂ) * (χ (r : ZMod q) * (((r : ℕ) : ℂ) ^ ((Δ : ℂ) * Complex.I)))) -
          (if χ = 1 then
              (∫ v in Set.Ioi (0 : ℝ), (u1 v : ℂ) * ((v : ℂ) ^ ((Δ : ℂ) * Complex.I))) *
                ((Y : ℂ) ^ (1 + (Δ : ℂ) * Complex.I))
            else 0)‖ ≤
        Cu * Real.sqrt Y * (Real.log Y) ^ 2 * Real.log (3 * q * (1 + |Δ|)))
    {X : ℝ} (hX : Real.exp 4 ≤ X) (χ : Σ f : ℕ, DirichletCharacter ℂ f) (hf : 1 ≤ χ.1)
    (hprim : χ.2.IsPrimitive) (ω : ℝ) (hω : χ.1 ≠ 1 ∨ 40 ≤ |ω|) {R : ℝ}
    (hR : Cu * Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * (χ.1 : ℝ) * (1 + |ω|)) ≤ R) :
    ‖wsumC X χ ω‖ ≤ R + X / 20 := by
  obtain ⟨f, ψ⟩ := χ
  simp only at hf hprim hω hR
  haveI : NeZero f := ⟨by omega⟩
  have h := hC f ψ ω X hX
  have hXpos : 0 < X := lt_of_lt_of_le (Real.exp_pos 4) hX
  unfold wsumC
  simp only
  by_cases hψ : ψ = 1
  · rw [if_pos hψ] at h
    have hf1 : f = 1 := by
      have := hprim
      rw [DirichletCharacter.isPrimitive_def, hψ, DirichletCharacter.conductor_one] at this
      exact this.symm
    have hω40 : 40 ≤ |ω| := by
      rcases hω with h1 | h1
      · exact absurd hf1 h1
      · exact h1
    have hmain : ‖(∫ v in Set.Ioi (0 : ℝ), (u1 v : ℂ) * ((v : ℂ) ^ ((ω : ℂ) * Complex.I))) *
                ((X : ℂ) ^ (1 + (ω : ℂ) * Complex.I))‖ ≤ X / 20 := by
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hXpos]
      have hre : (1 + (ω : ℂ) * Complex.I).re = 1 := by simp
      rw [hre, Real.rpow_one]
      have h1 := mellin_u1_bound ω
      have h2 : 40 ≤ ‖(1 : ℂ) + (ω : ℂ) * Complex.I‖ := by
        have := Complex.abs_im_le_norm ((1 : ℂ) + (ω : ℂ) * Complex.I)
        have him : ((1 : ℂ) + (ω : ℂ) * Complex.I).im = ω := by simp
        rw [him] at this
        linarith
      have h3 : 2 / ‖(1 : ℂ) + (ω : ℂ) * Complex.I‖ ≤ 1 / 20 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      calc _ ≤ (1 / 20) * X := mul_le_mul_of_nonneg_right (h1.trans h3) hXpos.le
        _ = X / 20 := by ring
    calc _ = ‖(∑ r ∈ Qset X, ((wt X r : ℝ) : ℂ) * (ψ (r : ZMod f) * (((r : ℕ) : ℂ) ^ ((ω : ℂ) * Complex.I)))
              - (∫ v in Set.Ioi (0 : ℝ), (u1 v : ℂ) * ((v : ℂ) ^ ((ω : ℂ) * Complex.I))) *
                ((X : ℂ) ^ (1 + (ω : ℂ) * Complex.I))) +
              (∫ v in Set.Ioi (0 : ℝ), (u1 v : ℂ) * ((v : ℂ) ^ ((ω : ℂ) * Complex.I))) *
                ((X : ℂ) ^ (1 + (ω : ℂ) * Complex.I))‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ R + X / 20 := by
        have := h.trans hR
        linarith
  · rw [if_neg hψ, sub_zero] at h
    have := h.trans hR
    linarith [hXpos]

private lemma W_lower {Cu : ℝ}
    (hC : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (Δ Y : ℝ), Real.exp 4 ≤ Y →
      ‖(∑ r ∈ Qset Y, ((wt Y r : ℝ) : ℂ) * (χ (r : ZMod q) * (((r : ℕ) : ℂ) ^ ((Δ : ℂ) * Complex.I)))) -
          (if χ = 1 then
              (∫ v in Set.Ioi (0 : ℝ), (u1 v : ℂ) * ((v : ℂ) ^ ((Δ : ℂ) * Complex.I))) *
                ((Y : ℂ) ^ (1 + (Δ : ℂ) * Complex.I))
            else 0)‖ ≤
        Cu * Real.sqrt Y * (Real.log Y) ^ 2 * Real.log (3 * q * (1 + |Δ|)))
    {X : ℝ} (hX : Real.exp 4 ≤ X)
    (hX1 : Cu * Real.sqrt X * (Real.log X) ^ 2 * Real.log 3 ≤ X / 100) :
    29 / 100 * X ≤ Wsum X := by
  have h := hC 1 (1 : DirichletCharacter ℂ 1) 0 X hX
  have hXpos : 0 < X := lt_of_lt_of_le (Real.exp_pos 4) hX
  have e1 : ∀ r : ℕ, (1 : DirichletCharacter ℂ 1) (r : ZMod 1) = 1 := fun r =>
    MulChar.one_apply (isUnit_of_subsingleton _)
  simp only [e1, if_true, Complex.ofReal_zero, zero_mul, Complex.cpow_zero, mul_one, one_mul,
    Nat.cast_one, abs_zero, add_zero, mul_zero, Complex.cpow_one, Complex.ofReal_one] at h
  have e2 : ∑ r ∈ Qset X, ((wt X r : ℝ) : ℂ) = ((Wsum X : ℝ) : ℂ) := by
    unfold Wsum; push_cast; rfl
  rw [e2] at h
  have e3 : (∫ v in Set.Ioi (0 : ℝ), (u1 v : ℂ)) = ((∫ v in Set.Ioi (0 : ℝ), u1 v : ℝ) : ℂ) :=
    integral_ofReal
  rw [e3, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
  have h1 := (abs_le.1 h).1
  have h3 : 3 / 10 * X ≤ (∫ v in Set.Ioi (0 : ℝ), u1 v) * X :=
    mul_le_mul_of_nonneg_right integral_u1_ge hXpos.le
  linarith

end T11
end CarmichaelShort
namespace CarmichaelShort
namespace T11

private noncomputable def aF (χ : Σ f : ℕ, DirichletCharacter ℂ f) (ω : ℝ) (q : ℕ) : ℝ :=
  ‖(1 + χ.2 (q : ZMod χ.1) * (((q : ℕ) : ℂ) ^ ((ω : ℂ) * Complex.I))) / 2‖

private lemma aF_nonneg (χ : Σ f : ℕ, DirichletCharacter ℂ f) (ω : ℝ) (q : ℕ) : 0 ≤ aF χ ω q :=
  norm_nonneg _

private lemma norm_z_le (χ : Σ f : ℕ, DirichletCharacter ℂ f) (ω : ℝ) {q : ℕ} (hq : 0 < q) :
    ‖χ.2 (q : ZMod χ.1) * (((q : ℕ) : ℂ) ^ ((ω : ℂ) * Complex.I))‖ ≤ 1 := by
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos hq]
  have : ((ω : ℂ) * Complex.I).re = 0 := by simp
  rw [this, Real.rpow_zero, mul_one]
  exact DirichletCharacter.norm_le_one _ _

private lemma aF_le_one (χ : Σ f : ℕ, DirichletCharacter ℂ f) (ω : ℝ) {q : ℕ} (hq : 0 < q) :
    aF χ ω q ≤ 1 := by
  have hz := norm_z_le χ ω hq
  unfold aF
  rw [norm_div]
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h2]
  have := norm_add_le (1 : ℂ) (χ.2 (q : ZMod χ.1) * (((q : ℕ) : ℂ) ^ ((ω : ℂ) * Complex.I)))
  rw [norm_one] at this
  rw [div_le_one (by norm_num)]
  linarith

private lemma aF_sq_le {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖(1 + z) / 2‖ ^ 2 ≤ (1 + z.re) / 2 := by
  have h1 : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have := Complex.sq_norm z
    rw [Complex.normSq_apply] at this
    nlinarith [norm_nonneg z]
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  nlinarith

private lemma rho_bound {X : ℝ} (hX : 0 < X) (χ : Σ f : ℕ, DirichletCharacter ℂ f) (ω : ℝ)
    (hW : 29 / 100 * X ≤ Wsum X) (hS : ‖wsumC X χ ω‖ ≤ 51 / 1000 * X) :
    ∑ q ∈ Qset X, wt X q * aF χ ω q ≤ 77 / 100 * Wsum X := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 77 / 100 := ⟨_, rfl⟩
  have key : ∀ q ∈ Qset X, 2 * c * (wt X q * aF χ ω q) ≤
      wt X q * ((1 + (χ.2 (q : ZMod χ.1) * (((q : ℕ) : ℂ) ^ ((ω : ℂ) * Complex.I))).re) / 2 + c ^ 2) := by
    intro q hq
    have hq0 : 0 < q := ((mem_Qset hX.le).1 hq).1.pos
    have hw := wt_nonneg hX.le hq
    have h1 := aF_sq_le (norm_z_le χ ω hq0)
    have h2 : aF χ ω q ^ 2 ≤ (1 + (χ.2 (q : ZMod χ.1) * (((q : ℕ) : ℂ) ^ ((ω : ℂ) * Complex.I))).re) / 2 := h1
    have h3 : 2 * c * aF χ ω q ≤ aF χ ω q ^ 2 + c ^ 2 := by nlinarith [sq_nonneg (aF χ ω q - c)]
    have h4 : 2 * c * aF χ ω q ≤ (1 + (χ.2 (q : ZMod χ.1) * (((q : ℕ) : ℂ) ^ ((ω : ℂ) * Complex.I))).re) / 2 + c ^ 2 := by
      linarith
    calc 2 * c * (wt X q * aF χ ω q) = wt X q * (2 * c * aF χ ω q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 hw
  have hsum := Finset.sum_le_sum key
  have e1 : ∑ q ∈ Qset X, 2 * c * (wt X q * aF χ ω q) = 2 * c * ∑ q ∈ Qset X, wt X q * aF χ ω q := by
    rw [Finset.mul_sum]
  have hre : (wsumC X χ ω).re = ∑ q ∈ Qset X, wt X q *
      (χ.2 (q : ZMod χ.1) * (((q : ℕ) : ℂ) ^ ((ω : ℂ) * Complex.I))).re := by
    unfold wsumC
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro q _
    exact Complex.re_ofReal_mul _ _
  have e2 : ∑ q ∈ Qset X, wt X q * ((1 + (χ.2 (q : ZMod χ.1) * (((q : ℕ) : ℂ) ^ ((ω : ℂ) * Complex.I))).re) / 2 + c ^ 2)
      = (1 / 2 + c ^ 2) * Wsum X + (wsumC X χ ω).re / 2 := by
    rw [hre]
    unfold Wsum
    rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q _
    ring
  have hre_le : (wsumC X χ ω).re ≤ 51 / 1000 * X := (Complex.re_le_norm _).trans hS
  rw [e1, e2] at hsum
  rw [hc] at hsum
  nlinarith
end T11
end CarmichaelShort
namespace CarmichaelShort
namespace T11

private lemma exists_good_tuple {k : ℕ} (A Q₀ : Finset ℕ) (p : ℕ → ℝ) (M B : ℝ)
    (hp0 : ∀ q ∈ A, 0 ≤ p q) (hp1 : ∑ q ∈ A, p q = 1) (hpM : ∀ q ∈ A, p q ≤ M) (hM0 : 0 ≤ M)
    (hM : (k : ℝ) * (k + Q₀.card) * M ≤ 1 / 3)
    (G : (Fin k → ℕ) → ℝ) (hG0 : ∀ t ∈ Fintype.piFinset (fun _ : Fin k => A), 0 ≤ G t)
    (hG : ∑ t ∈ Fintype.piFinset (fun _ : Fin k => A), tw p t * G t ≤ B) :
    ∃ t ∈ Fintype.piFinset (fun _ : Fin k => A),
      Function.Injective t ∧ (∀ j, t j ∉ Q₀) ∧ G t ≤ 3 / 2 * B := by
  classical
  set pi := Fintype.piFinset (fun _ : Fin k => A) with hpi
  by_contra hcon
  push Not at hcon
  have hbad := (bad_mass (k := k) A Q₀ p M hp0 hp1 hpM hM0).trans hM
  have htw : ∀ t ∈ pi, 0 ≤ tw p t := fun t ht => tw_nonneg A p hp0 t ht
  -- good tuples
  set Gd := pi.filter (fun t => Function.Injective t ∧ ∀ j, t j ∉ Q₀) with hGd
  have hmass : 2 / 3 ≤ ∑ t ∈ Gd, tw p t := by
    have h1 : ∑ t ∈ pi, tw p t * (if (Function.Injective t ∧ ∀ j, t j ∉ Q₀) then (0 : ℝ) else 1) +
        ∑ t ∈ Gd, tw p t = ∑ t ∈ pi, tw p t := by
      rw [hGd, Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro t _
      split_ifs <;> ring
    rw [sum_tw (k := k) A p hp1] at h1
    linarith
  have hGdpi : Gd ⊆ pi := Finset.filter_subset _ _
  have hpos : ∃ t ∈ Gd, 0 < tw p t := by
    by_contra hno
    push Not at hno
    have : ∑ t ∈ Gd, tw p t ≤ 0 := Finset.sum_nonpos hno
    linarith
  obtain ⟨t0, ht0, ht0pos⟩ := hpos
  have hB : 0 ≤ B := by
    refine le_trans (Finset.sum_nonneg (fun t ht => mul_nonneg (htw t ht) (hG0 t ht))) hG
  have hlt : ∑ t ∈ Gd, tw p t * (3 / 2 * B) < ∑ t ∈ Gd, tw p t * G t := by
    apply Finset.sum_lt_sum
    · intro t ht
      have ht' := Finset.mem_filter.1 ht
      exact mul_le_mul_of_nonneg_left (hcon t ht'.1 ht'.2.1 ht'.2.2).le (htw t ht'.1)
    · refine ⟨t0, ht0, ?_⟩
      have ht' := Finset.mem_filter.1 ht0
      exact mul_lt_mul_of_pos_left (hcon t0 ht'.1 ht'.2.1 ht'.2.2) ht0pos
  have hsub : ∑ t ∈ Gd, tw p t * G t ≤ ∑ t ∈ pi, tw p t * G t :=
    Finset.sum_le_sum_of_subset_of_nonneg hGdpi
      (fun t ht _ => mul_nonneg (htw t ht) (hG0 t ht))
  rw [← Finset.sum_mul] at hlt
  nlinarith

private lemma fubini_tuples {k : ℕ} (A : Finset ℕ) (p : ℕ → ℝ) (hp0 : ∀ q ∈ A, 0 ≤ p q)
    (E : Set ℝ) (hE : MeasurableSet E) (hEfin : MeasureTheory.volume E ≠ ⊤)
    (a : ℝ → ℕ → ℝ) (ha_cont : ∀ q ∈ A, Continuous (fun ω => a ω q))
    (ha0 : ∀ ω, ∀ q ∈ A, 0 ≤ a ω q) (ha1 : ∀ ω, ∀ q ∈ A, a ω q ≤ 1)
    (ρ : ℝ) (hρ : ∀ ω ∈ E, ∑ q ∈ A, p q * a ω q ≤ ρ) :
    ∑ t ∈ Fintype.piFinset (fun _ : Fin k => A), tw p t * ∫ ω in E, ∏ j, a ω (t j)
      ≤ ρ ^ k * (MeasureTheory.volume E).toReal := by
  classical
  set pi := Fintype.piFinset (fun _ : Fin k => A) with hpi
  have hint : ∀ t ∈ pi, MeasureTheory.IntegrableOn (fun ω => tw p t * ∏ j, a ω (t j)) E := by
    intro t ht
    have hmem : ∀ j, t j ∈ A := Fintype.mem_piFinset.1 ht
    apply MeasureTheory.Measure.integrableOn_of_bounded hEfin (M := tw p t)
    · exact (continuous_const.mul (continuous_finset_prod _
        (fun j _ => ha_cont (t j) (hmem j)))).aestronglyMeasurable
    · apply Filter.Eventually.of_forall
      intro ω
      have h0 : 0 ≤ ∏ j, a ω (t j) := Finset.prod_nonneg (fun j _ => ha0 ω _ (hmem j))
      have h1 : ∏ j, a ω (t j) ≤ 1 :=
        Finset.prod_le_one (fun j _ => ha0 ω _ (hmem j)) (fun j _ => ha1 ω _ (hmem j))
      have htw := tw_nonneg A p hp0 t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg htw h0)]
      calc tw p t * ∏ j, a ω (t j) ≤ tw p t * 1 := mul_le_mul_of_nonneg_left h1 htw
        _ = tw p t := mul_one _
  have e1 : ∑ t ∈ pi, tw p t * ∫ ω in E, ∏ j, a ω (t j) =
      ∫ ω in E, ∑ t ∈ pi, tw p t * ∏ j, a ω (t j) := by
    rw [MeasureTheory.integral_finsetSum _ (fun t ht => hint t ht)]
    apply Finset.sum_congr rfl
    intro t _
    rw [MeasureTheory.integral_const_mul]
  rw [e1]
  have hfin : MeasureTheory.IntegrableOn (fun ω => ∑ t ∈ pi, tw p t * ∏ j, a ω (t j)) E :=
    MeasureTheory.integrable_finset_sum _ (fun t ht => hint t ht)
  have hconst : MeasureTheory.IntegrableOn (fun _ : ℝ => ρ ^ k) E :=
    MeasureTheory.integrableOn_const hEfin
  calc ∫ ω in E, ∑ t ∈ pi, tw p t * ∏ j, a ω (t j) ≤ ∫ _ in E, ρ ^ k := by
        apply MeasureTheory.setIntegral_mono_on hfin hconst hE
        intro ω hω
        have := sum_tw_mul_prod (k := k) A p (fun q => a ω q)
        rw [this]
        apply pow_le_pow_left₀
        · exact Finset.sum_nonneg (fun q hq => mul_nonneg (hp0 q hq) (ha0 ω q hq))
        · exact hρ ω hω
    _ = ρ ^ k * (MeasureTheory.volume E).toReal := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def]; ring

end T11
end CarmichaelShort
namespace CarmichaelShort
namespace T11

private lemma asym_bound (C : ℝ) :
    ∃ X₁ : ℝ, ∀ X : ℝ, X₁ ≤ X → C * Real.sqrt X * (Real.log X) ^ 2 ≤ X / 100 := by
  obtain ⟨c, hcpos, hcdef⟩ : ∃ c : ℝ, 0 < c ∧ c * (|C| + 1) = 1 / 400 :=
    ⟨1 / (400 * (|C| + 1)), by positivity, by field_simp⟩
  have h1 := (Real.isLittleO_pow_log_id_atTop (n := 2)).def hcpos
  have h2 := Real.tendsto_sqrt_atTop.eventually h1
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.1 (h2.and (Filter.eventually_ge_atTop 1))
  refine ⟨X₁, fun X hX => ?_⟩
  obtain ⟨h3, h4⟩ := hX₁ X hX
  have hXpos : 0 < X := by linarith
  have hs0 : 0 ≤ Real.sqrt X := Real.sqrt_nonneg X
  have hsq : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hXpos.le
  simp only [Function.comp, id, Real.norm_eq_abs] at h3
  rw [Real.log_sqrt hXpos.le, abs_of_nonneg (sq_nonneg _), abs_of_nonneg hs0] at h3
  have hl2 : (Real.log X) ^ 2 ≤ 4 * c * Real.sqrt X := by nlinarith
  have hCa : C ≤ |C| := le_abs_self C
  have hs2 : 0 ≤ Real.sqrt X * (Real.log X) ^ 2 := mul_nonneg hs0 (sq_nonneg _)
  calc C * Real.sqrt X * (Real.log X) ^ 2 = C * (Real.sqrt X * (Real.log X) ^ 2) := by ring
    _ ≤ |C| * (Real.sqrt X * (Real.log X) ^ 2) := mul_le_mul_of_nonneg_right hCa hs2
    _ ≤ |C| * (Real.sqrt X * (4 * c * Real.sqrt X)) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg C)
        exact mul_le_mul_of_nonneg_left hl2 hs0
    _ = 4 * c * |C| * X := by
        have e : |C| * (Real.sqrt X * (4 * c * Real.sqrt X)) = 4 * c * |C| * (Real.sqrt X * Real.sqrt X) := by ring
        rw [e, hsq]
    _ ≤ X / 100 := by
        have : 4 * c * |C| ≤ 1 / 100 := by nlinarith [abs_nonneg C]
        nlinarith

private lemma continuous_cellSum (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (χ : Σ f : ℕ, DirichletCharacter ℂ f) : Continuous (fun ω : ℝ => cellSum P χ ω) := by
  unfold cellSum
  apply continuous_finset_sum
  intro p hp
  apply continuous_const.mul
  have hp0 : ((p : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (hP p hp).ne_zero
  exact Continuous.const_cpow (by fun_prop) (Or.inl hp0)

private lemma measurableSet_exc (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (T η : ℝ)
    (χ : Σ f : ℕ, DirichletCharacter ℂ f) : MeasurableSet (exceptionalSet P T η χ) := by
  have hc := continuous_cellSum P hP χ
  have : IsClosed {ω : ℝ | |ω| ≤ T ∧ η * (P.card : ℝ) ≤ ‖cellSum P χ ω‖} :=
    IsClosed.inter (isClosed_le continuous_abs continuous_const)
      (isClosed_le continuous_const hc.norm)
  exact this.measurableSet

private lemma exc'_subset (P : Finset ℕ) (T η : ℝ) (χ : Σ f : ℕ, DirichletCharacter ℂ f) :
    exceptionalSet' P T η χ ⊆ exceptionalSet P T η χ := by
  unfold exceptionalSet'
  split_ifs
  · exact fun ω hω => hω.1
  · exact fun ω hω => hω


private lemma exc'_cond {P : Finset ℕ} {T η : ℝ} {χ : Σ f : ℕ, DirichletCharacter ℂ f} {ω : ℝ}
    (h : ω ∈ exceptionalSet' P T η χ) : |ω| ≤ T ∧ (χ.1 ≠ 1 ∨ 40 ≤ |ω|) := by
  have h0 := exc'_subset P T η χ h
  refine ⟨h0.1, ?_⟩
  unfold exceptionalSet' at h
  by_cases h1 : χ.1 = 1
  · rw [if_pos h1] at h
    exact Or.inr h.2
  · exact Or.inl h1

private lemma measurableSet_exc' (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (T η : ℝ)
    (χ : Σ f : ℕ, DirichletCharacter ℂ f) : MeasurableSet (exceptionalSet' P T η χ) := by
  unfold exceptionalSet'
  split_ifs
  · exact (measurableSet_exc P hP T η χ).inter (isClosed_le continuous_const continuous_abs).measurableSet
  · exact measurableSet_exc P hP T η χ

private lemma volume_exc_ne_top (P : Finset ℕ) (T η : ℝ) (χ : Σ f : ℕ, DirichletCharacter ℂ f) :
    MeasureTheory.volume (exceptionalSet P T η χ) ≠ ⊤ := by
  have hsub : exceptionalSet P T η χ ⊆ Set.Icc (-T) T := by
    intro ω hω
    have := abs_le.1 hω.1
    exact ⟨this.1, this.2⟩
  exact ((MeasureTheory.measure_mono hsub).trans_lt measure_Icc_lt_top).ne

private lemma finite_X (P : Finset ℕ) (D T η K : ℝ)
    (hK : ∀ S : Finset (Σ f : ℕ, DirichletCharacter ℂ f),
        (∀ χ ∈ S, IsPrimCond D χ ∧ (exceptionalSet P T η χ).Nonempty) → (S.card : ℝ) ≤ K) :
    {χ : Σ f : ℕ, DirichletCharacter ℂ f | IsPrimCond D χ ∧ (exceptionalSet P T η χ).Nonempty}.Finite := by
  by_contra hinf
  obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (⌈K⌉₊ + 1)
  have h := hK t (fun χ hχ => ht hχ)
  rw [hcard] at h
  push_cast at h
  have := Nat.le_ceil K
  linarith

end T11
end CarmichaelShort
namespace CarmichaelShort
namespace T11

private lemma aF_zero (χ : Σ f : ℕ, DirichletCharacter ℂ f) (q : ℕ) :
    aF χ 0 q = ‖(1 + χ.2 (q : ZMod χ.1)) / 2‖ := by
  unfold aF
  simp

private lemma continuous_aF (χ : Σ f : ℕ, DirichletCharacter ℂ f) {q : ℕ} (hq : 0 < q) :
    Continuous (fun ω : ℝ => aF χ ω q) := by
  unfold aF
  have hq0 : ((q : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have := Continuous.const_cpow (b := ((q : ℕ) : ℂ)) (f := fun ω : ℝ => (ω : ℂ) * Complex.I)
    (by fun_prop) (Or.inl hq0)
  exact ((continuous_const.add (continuous_const.mul this)).div_const 2).norm

open Classical in
private lemma core {X : ℝ} (hX : 1 < X) (hlogX : 0 ≤ Real.log X) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (D T η Kv : ℝ) (hT : 0 ≤ T) (Q₀ : Finset ℕ) (k : ℕ)
    (hkQ : 12 * k * (k + Q₀.card) * Real.log X ≤ X)
    (hW : 29 / 100 * X ≤ Wsum X)
    (hρ : ∀ (χ : Σ f : ℕ, DirichletCharacter ℂ f) (ω : ℝ), IsPrimCond D χ → |ω| ≤ T →
        (χ.1 ≠ 1 ∨ 40 ≤ |ω|) → ∑ q ∈ Qset X, wt X q * aF χ ω q ≤ 77 / 100 * Wsum X)
    (hKcard : ∀ S : Finset (Σ f : ℕ, DirichletCharacter ℂ f),
        (∀ χ ∈ S, IsPrimCond D χ ∧ (exceptionalSet P T η χ).Nonempty) → (S.card : ℝ) ≤ Kv)
    (hKmeas : ∀ S : Finset (Σ f : ℕ, DirichletCharacter ℂ f), (∀ χ ∈ S, IsPrimCond D χ) →
        ∑ χ ∈ S, (MeasureTheory.volume (exceptionalSet P T η χ)).toReal ≤ 2 * Kv) :
    ∃ qs : Fin k → ℕ, Function.Injective qs ∧
      (∀ j, (qs j).Prime ∧ 0.55 * X < qs j ∧ (qs j : ℝ) < 0.95 * X ∧ qs j ∉ Q₀) ∧
      ∀ S : Finset (Σ f : ℕ, DirichletCharacter ℂ f), (∀ χ ∈ S, IsPrimCond D χ) →
        (∑ χ ∈ S.filter (fun χ => χ.1 ≠ 1 ∧ (0 : ℝ) ∈ exceptionalSet P T η χ),
            ∏ j, ‖(1 + χ.2 (qs j : ZMod χ.1)) / 2‖) +
          ∑ χ ∈ S, ∫ ω in exceptionalSet' P T η χ,
            ∏ j, ‖(1 + χ.2 (qs j : ZMod χ.1) * (((qs j : ℕ) : ℂ) ^ ((ω : ℂ) * Complex.I))) / 2‖ ≤
          9 / 2 * Kv * (0.77 : ℝ) ^ k := by
  have h77k : (0.77 : ℝ) ^ k = (77 / 100 : ℝ) ^ k := by norm_num
  rw [h77k]
  have hXpos : 0 < X := by linarith
  have hWpos : 0 < Wsum X := by linarith
  have hρ77 : (0 : ℝ) ≤ 77 / 100 := by norm_num
  obtain ⟨p, hpdef⟩ : ∃ p : ℕ → ℝ, ∀ q, p q = wt X q / Wsum X := ⟨_, fun _ => rfl⟩
  have hp0 : ∀ q ∈ Qset X, 0 ≤ p q := fun q hq => by
    rw [hpdef]; exact div_nonneg (wt_nonneg hXpos.le hq) hWpos.le
  have hp1 : ∑ q ∈ Qset X, p q = 1 := by
    simp_rw [hpdef]
    rw [← Finset.sum_div]
    exact div_self hWpos.ne'
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = Real.log X / (29 / 100 * X) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hMdef]; exact div_nonneg hlogX (by positivity)
  have hpM : ∀ q ∈ Qset X, p q ≤ M := by
    intro q hq
    rw [hpdef, hMdef]
    have h1 := wt_le_log hXpos.le hq
    calc wt X q / Wsum X ≤ Real.log X / Wsum X := div_le_div_of_nonneg_right h1 hWpos.le
      _ ≤ Real.log X / (29 / 100 * X) := div_le_div_of_nonneg_left hlogX (by positivity) hW
  have hM : (k : ℝ) * (k + Q₀.card) * M ≤ 1 / 3 := by
    rw [hMdef]
    have e : (k : ℝ) * (k + Q₀.card) * (Real.log X / (29 / 100 * X)) =
        ((k : ℝ) * (k + Q₀.card) * Real.log X) / (29 / 100 * X) := by ring
    rw [e, div_le_iff₀ (by positivity)]
    nlinarith
  -- the finite set of exceptional characters
  have hfin := finite_X P D T η Kv hKcard
  obtain ⟨Sstar, hSstar⟩ : ∃ Sstar : Finset (Σ f : ℕ, DirichletCharacter ℂ f),
      ∀ χ, χ ∈ Sstar ↔ IsPrimCond D χ ∧ (exceptionalSet P T η χ).Nonempty :=
    ⟨hfin.toFinset, fun χ => by simp⟩
  -- rho bound in terms of p
  have hρp : ∀ χ : (Σ f : ℕ, DirichletCharacter ℂ f), ∀ ω : ℝ, IsPrimCond D χ → |ω| ≤ T →
      (χ.1 ≠ 1 ∨ 40 ≤ |ω|) → ∑ q ∈ Qset X, p q * aF χ ω q ≤ 77 / 100 := by
    intro χ ω h1 h2 h3
    have := hρ χ ω h1 h2 h3
    calc ∑ q ∈ Qset X, p q * aF χ ω q = (∑ q ∈ Qset X, wt X q * aF χ ω q) / Wsum X := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro q _
          rw [hpdef]; ring
      _ ≤ 77 / 100 := by rw [div_le_iff₀ hWpos]; linarith
  -- the function G
  obtain ⟨G, hGdef⟩ : ∃ G : (Fin k → ℕ) → ℝ, ∀ t, G t =
      (∑ χ ∈ Sstar.filter (fun χ => χ.1 ≠ 1 ∧ (0 : ℝ) ∈ exceptionalSet P T η χ),
          ∏ j, aF χ 0 (t j)) +
        ∑ χ ∈ Sstar, ∫ ω in exceptionalSet' P T η χ, ∏ j, aF χ ω (t j) := ⟨_, fun _ => rfl⟩
  have hG0 : ∀ t ∈ Fintype.piFinset (fun _ : Fin k => Qset X), 0 ≤ G t := by
    intro t _
    rw [hGdef]
    refine add_nonneg (Finset.sum_nonneg (fun χ _ => Finset.prod_nonneg (fun j _ => aF_nonneg _ _ _)))
      (Finset.sum_nonneg (fun χ _ => MeasureTheory.integral_nonneg
        (fun ω => Finset.prod_nonneg (fun j _ => aF_nonneg _ _ _))))
  have hF1 : ((Sstar.filter (fun χ => χ.1 ≠ 1 ∧ (0 : ℝ) ∈ exceptionalSet P T η χ)).card : ℝ) ≤ Kv := by
    apply hKcard
    intro χ hχ
    exact (hSstar χ).1 (Finset.mem_filter.1 hχ).1
  have hGsum : ∑ t ∈ Fintype.piFinset (fun _ : Fin k => Qset X), tw p t * G t ≤
      3 * Kv * (77 / 100 : ℝ) ^ k := by
    have hA1 : ∑ t ∈ Fintype.piFinset (fun _ : Fin k => Qset X), tw p t *
        (∑ χ ∈ Sstar.filter (fun χ => χ.1 ≠ 1 ∧ (0 : ℝ) ∈ exceptionalSet P T η χ),
          ∏ j, aF χ 0 (t j)) ≤ Kv * (77 / 100 : ℝ) ^ k := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      calc _ ≤ ∑ χ ∈ Sstar.filter (fun χ => χ.1 ≠ 1 ∧ (0 : ℝ) ∈ exceptionalSet P T η χ),
            (77 / 100 : ℝ) ^ k := by
            apply Finset.sum_le_sum
            intro χ hχ
            have hχ' := Finset.mem_filter.1 hχ
            have hpc := (hSstar χ).1 hχ'.1
            rw [sum_tw_mul_prod (k := k) (Qset X) p (fun q => aF χ 0 q)]
            apply pow_le_pow_left₀
            · exact Finset.sum_nonneg (fun q hq => mul_nonneg (hp0 q hq) (aF_nonneg _ _ _))
            · have := hρp χ 0 hpc.1 (by simpa using hT) (Or.inl hχ'.2.1)
              simpa using this
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ Kv * (77 / 100 : ℝ) ^ k := by
            apply mul_le_mul_of_nonneg_right hF1 (pow_nonneg (by norm_num) _)
    have hA2 : ∑ t ∈ Fintype.piFinset (fun _ : Fin k => Qset X), tw p t *
        (∑ χ ∈ Sstar, ∫ ω in exceptionalSet' P T η χ, ∏ j, aF χ ω (t j)) ≤
        2 * Kv * (77 / 100 : ℝ) ^ k := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      calc _ ≤ ∑ χ ∈ Sstar, (77 / 100 : ℝ) ^ k *
            (MeasureTheory.volume (exceptionalSet P T η χ)).toReal := by
            apply Finset.sum_le_sum
            intro χ hχ
            have hpc := ((hSstar χ).1 hχ).1
            have hf := fubini_tuples (k := k) (Qset X) p hp0 (exceptionalSet' P T η χ)
              (measurableSet_exc' P hP T η χ)
              (ne_top_of_le_ne_top (volume_exc_ne_top P T η χ)
                (MeasureTheory.measure_mono (exc'_subset P T η χ)))
              (fun ω q => aF χ ω q)
              (fun q hq => continuous_aF χ ((mem_Qset hXpos.le).1 hq).1.pos)
              (fun ω q hq => aF_nonneg _ _ _)
              (fun ω q hq => aF_le_one χ ω ((mem_Qset hXpos.le).1 hq).1.pos)
              (77 / 100)
              (fun ω hω => hρp χ ω hpc (exc'_cond hω).1 (exc'_cond hω).2)
            refine hf.trans ?_
            apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by norm_num) _)
            exact ENNReal.toReal_mono (volume_exc_ne_top P T η χ)
              (MeasureTheory.measure_mono (exc'_subset P T η χ))
        _ = (77 / 100 : ℝ) ^ k * ∑ χ ∈ Sstar,
              (MeasureTheory.volume (exceptionalSet P T η χ)).toReal := by rw [Finset.mul_sum]
        _ ≤ (77 / 100 : ℝ) ^ k * (2 * Kv) :=
            mul_le_mul_of_nonneg_left (hKmeas Sstar (fun χ hχ => ((hSstar χ).1 hχ).1))
              (pow_nonneg (by norm_num) _)
        _ = 2 * Kv * (77 / 100 : ℝ) ^ k := by ring
    calc ∑ t ∈ Fintype.piFinset (fun _ : Fin k => Qset X), tw p t * G t
        = ∑ t ∈ Fintype.piFinset (fun _ : Fin k => Qset X), (tw p t *
          (∑ χ ∈ Sstar.filter (fun χ => χ.1 ≠ 1 ∧ (0 : ℝ) ∈ exceptionalSet P T η χ),
            ∏ j, aF χ 0 (t j)) + tw p t *
          (∑ χ ∈ Sstar, ∫ ω in exceptionalSet' P T η χ, ∏ j, aF χ ω (t j))) := by
          apply Finset.sum_congr rfl
          intro t _
          rw [hGdef t, mul_add]
      _ = _ := Finset.sum_add_distrib
      _ ≤ Kv * (77 / 100 : ℝ) ^ k + 2 * Kv * (77 / 100 : ℝ) ^ k := add_le_add hA1 hA2
      _ = 3 * Kv * (77 / 100 : ℝ) ^ k := by ring
  obtain ⟨t, ht, hinj, hQ, hGt⟩ := exists_good_tuple (Qset X) Q₀ p M (3 * Kv * (77 / 100 : ℝ) ^ k)
    hp0 hp1 hpM hM0 hM G hG0 hGsum
  refine ⟨t, hinj, ?_, ?_⟩
  · intro j
    have := (mem_Qset hXpos.le).1 ((Fintype.mem_piFinset.1 ht) j)
    exact ⟨this.1, this.2.1, this.2.2, hQ j⟩
  · intro S hS
    have hFsub : S.filter (fun χ => χ.1 ≠ 1 ∧ (0 : ℝ) ∈ exceptionalSet P T η χ) ⊆
        Sstar.filter (fun χ => χ.1 ≠ 1 ∧ (0 : ℝ) ∈ exceptionalSet P T η χ) := by
      intro χ hχ
      rw [Finset.mem_filter] at hχ ⊢
      exact ⟨(hSstar χ).2 ⟨hS χ hχ.1, ⟨0, hχ.2.2⟩⟩, hχ.2⟩
    have h1 : (∑ χ ∈ S.filter (fun χ => χ.1 ≠ 1 ∧ (0 : ℝ) ∈ exceptionalSet P T η χ),
            ∏ j, ‖(1 + χ.2 (t j : ZMod χ.1)) / 2‖) ≤
        ∑ χ ∈ Sstar.filter (fun χ => χ.1 ≠ 1 ∧ (0 : ℝ) ∈ exceptionalSet P T η χ),
          ∏ j, aF χ 0 (t j) := by
      calc _ = ∑ χ ∈ S.filter (fun χ => χ.1 ≠ 1 ∧ (0 : ℝ) ∈ exceptionalSet P T η χ),
            ∏ j, aF χ 0 (t j) := by
            apply Finset.sum_congr rfl; intro χ _
            apply Finset.prod_congr rfl; intro j _
            exact (aF_zero χ (t j)).symm
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hFsub
            (fun χ _ _ => Finset.prod_nonneg (fun j _ => aF_nonneg _ _ _))
    have h2 : (∑ χ ∈ S, ∫ ω in exceptionalSet' P T η χ, ∏ j, aF χ ω (t j)) ≤
        ∑ χ ∈ Sstar, ∫ ω in exceptionalSet' P T η χ, ∏ j, aF χ ω (t j) := by
      calc _ = ∑ χ ∈ S.filter (fun χ => χ ∈ Sstar),
            ∫ ω in exceptionalSet' P T η χ, ∏ j, aF χ ω (t j) := by
            symm
            apply Finset.sum_filter_of_ne
            intro χ hχ hne
            by_contra hn
            apply hne
            have hemp : ¬ (exceptionalSet P T η χ).Nonempty :=
              fun h => hn ((hSstar χ).2 ⟨hS χ hχ, h⟩)
            rw [Set.not_nonempty_iff_eq_empty] at hemp
            have h0 : exceptionalSet' P T η χ ⊆ ∅ := hemp ▸ exc'_subset P T η χ
            have : exceptionalSet' P T η χ = ∅ := Set.subset_empty_iff.1 h0
            rw [this]; simp
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun χ hχ => (Finset.mem_filter.1 hχ).2)
            (fun χ _ _ => MeasureTheory.integral_nonneg
              (fun ω => Finset.prod_nonneg (fun j _ => aF_nonneg _ _ _)))
    refine le_trans (le_of_eq rfl) (le_trans (add_le_add h1 h2) ?_)
    rw [← hGdef t]
    calc G t ≤ 3 / 2 * (3 * Kv * (77 / 100 : ℝ) ^ k) := hGt
      _ = 9 / 2 * Kv * (77 / 100 : ℝ) ^ k := by ring

end T11
end CarmichaelShort
namespace CarmichaelShort

open Classical in
private theorem correction_primes_of (hFew : FewStatement) (hTw : TwistedStatement)
    (hGRH : ABCarmichael.GRHStatement) :
    ∃ C₁ U₀ X₀ : ℝ, 1 ≤ C₁ ∧ 0 ≤ U₀ ∧ ∀ X : ℝ, X₀ ≤ X →
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ X / 3 < p ∧ (p : ℝ) ≤ X) →
    ∀ D T η : ℝ, X ≤ D → 0 ≤ T → 0 < η → η ≤ 1 / 3 →
    10 ^ 4 * C₁ * (Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D * (1 + T))) ≤ η ^ 2 * P.card →
    ∀ (Q₀ : Finset ℕ) (k : ℕ), 1 ≤ k →
    (∀ q ∈ Q₀, q.Prime ∧ 0.55 * X < q ∧ (q : ℝ) < 0.95 * X) →
    12 * k * (k + Q₀.card) * Real.log X ≤ X →
    ∃ qs : Fin k → ℕ, Function.Injective qs ∧
      (∀ j, (qs j).Prime ∧ 0.55 * X < qs j ∧ (qs j : ℝ) < 0.95 * X ∧ qs j ∉ Q₀) ∧
      ∀ S : Finset (Σ f : ℕ, DirichletCharacter ℂ f), (∀ χ ∈ S, IsPrimCond D χ) →
        (∑ χ ∈ S.filter (fun χ => χ.1 ≠ 1 ∧ (0 : ℝ) ∈ exceptionalSet P T η χ),
            ∏ j, ‖(1 + χ.2 (qs j : ZMod χ.1)) / 2‖) +
          ∑ χ ∈ S, ∫ ω in exceptionalSet' P T η χ,
            ∏ j, ‖(1 + χ.2 (qs j : ZMod χ.1) * (((qs j : ℕ) : ℂ) ^ ((ω : ℂ) * Complex.I))) / 2‖ ≤
          9 / 2 * (3 * (2 + U₀) * X / (η ^ 2 * P.card * Real.log X)) * (0.77 : ℝ) ^ k := by
  obtain ⟨C₁', U₀, X₀', hC₁', hU₀, hF⟩ := hFew hGRH
  obtain ⟨Cu, hCu⟩ := T11.twisted_finite hTw hGRH
  obtain ⟨X₁, hX₁⟩ := T11.asym_bound (Cu * Real.log 3)
  refine ⟨max (max C₁' Cu) 1, U₀, max X₀' (max X₁ (Real.exp 4)), le_max_right _ _, hU₀, ?_⟩
  intro X hX P hP D T η hXD hT hη hη3 hE Q₀ k hk hQ₀ hkQ
  have hX₀' : X₀' ≤ X := le_trans (le_max_left _ _) hX
  have hX₁X : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hXe : Real.exp 4 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
  have hXpos : 0 < X := lt_of_lt_of_le (Real.exp_pos 4) hXe
  have hlog4 : 4 ≤ Real.log X := (Real.le_log_iff_exp_le hXpos).2 hXe
  have hlogpos : 0 < Real.log X := by linarith
  have hX1 : (1 : ℝ) < X := (Real.log_pos_iff hXpos.le).1 hlogpos
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = max (max C₁' Cu) 1 := ⟨_, rfl⟩
  rw [← hC₁] at hE
  have hC1' : C₁' ≤ C₁ := by rw [hC₁]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hCuC : Cu ≤ C₁ := by rw [hC₁]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hC1 : 1 ≤ C₁ := by rw [hC₁]; exact le_max_right _ _
  have hDpos : 0 < D := by linarith
  have hL : 0 ≤ Real.log (3 * D * (1 + T)) :=
    Real.log_nonneg (by nlinarith [mul_nonneg hDpos.le hT])
  have hZ : 0 ≤ Real.sqrt X * (Real.log X) ^ 2 := mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  have hE0nn : 0 ≤ Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D * (1 + T)) :=
    mul_nonneg hZ hL
  have hNX : (P.card : ℝ) ≤ X := by
    have hsub : P ⊆ Finset.Icc 1 ⌊X⌋₊ := fun p hp =>
      Finset.mem_Icc.2 ⟨(hP p hp).1.one_lt.le, Nat.le_floor (hP p hp).2.2⟩
    have h1 := Finset.card_le_card hsub
    rw [Nat.card_Icc] at h1
    have h2 : P.card ≤ ⌊X⌋₊ := by omega
    calc (P.card : ℝ) ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast h2
      _ ≤ X := Nat.floor_le hXpos.le
  have hη2 : η ^ 2 ≤ 1 / 9 := by nlinarith
  have hE' : 10 ^ 4 * C₁' * (Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D * (1 + T))) ≤
      η ^ 2 * P.card := by
    refine le_trans ?_ hE
    apply mul_le_mul_of_nonneg_right _ hE0nn
    linarith
  have hC₁E : C₁ * (Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D * (1 + T))) ≤ X / 10 ^ 4 := by
    have h1 : η ^ 2 * P.card ≤ X / 9 := by
      calc η ^ 2 * P.card ≤ (1 / 9) * P.card :=
            mul_le_mul_of_nonneg_right hη2 (Nat.cast_nonneg _)
        _ ≤ X / 9 := by linarith
    linarith
  obtain ⟨hcells, hSc, hSm⟩ := hF X hX₀' P hP D T η hXD hT hη hη3 hE'
  have hW : 29 / 100 * X ≤ T11.Wsum X := by
    apply T11.W_lower hCu hXe
    calc Cu * Real.sqrt X * (Real.log X) ^ 2 * Real.log 3
        = (Cu * Real.log 3) * Real.sqrt X * (Real.log X) ^ 2 := by ring
      _ ≤ X / 100 := hX₁ X hX₁X
  have hρ : ∀ (χ : Σ f : ℕ, DirichletCharacter ℂ f) (ω : ℝ), IsPrimCond D χ → |ω| ≤ T →
      (χ.1 ≠ 1 ∨ 40 ≤ |ω|) →
      ∑ q ∈ T11.Qset X, T11.wt X q * T11.aF χ ω q ≤ 77 / 100 * T11.Wsum X := by
    intro χ ω hχ hω h3
    have hf1 : (1 : ℝ) ≤ χ.1 := by exact_mod_cast hχ.1
    have hfD : (χ.1 : ℝ) ≤ D := hχ.2.1
    have h1 : 1 ≤ 3 * (χ.1 : ℝ) * (1 + |ω|) := by nlinarith [abs_nonneg ω]
    have hLχ : Real.log (3 * (χ.1 : ℝ) * (1 + |ω|)) ≤ Real.log (3 * D * (1 + T)) :=
      Real.log_le_log (by linarith) (by gcongr)
    have hLχ0 : 0 ≤ Real.log (3 * (χ.1 : ℝ) * (1 + |ω|)) := Real.log_nonneg h1
    have hR : Cu * Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * (χ.1 : ℝ) * (1 + |ω|)) ≤
        C₁ * (Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D * (1 + T))) := by
      calc Cu * Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * (χ.1 : ℝ) * (1 + |ω|))
          = Cu * ((Real.sqrt X * (Real.log X) ^ 2) * Real.log (3 * (χ.1 : ℝ) * (1 + |ω|))) := by ring
        _ ≤ C₁ * ((Real.sqrt X * (Real.log X) ^ 2) * Real.log (3 * (χ.1 : ℝ) * (1 + |ω|))) :=
            mul_le_mul_of_nonneg_right hCuC (mul_nonneg hZ hLχ0)
        _ ≤ C₁ * ((Real.sqrt X * (Real.log X) ^ 2) * Real.log (3 * D * (1 + T))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLχ hZ) (by linarith)
    have hS := T11.wsum_small hCu hXe χ hχ.1 hχ.2.2 ω h3 hR
    have hS' : ‖T11.wsumC X χ ω‖ ≤ 51 / 1000 * X := by linarith
    exact T11.rho_bound hXpos χ ω hW hS'
  exact T11.core hX1 hlogpos.le P (fun p hp => (hP p hp).1) D T η _ hT Q₀ k hkQ hW hρ hSc hSm

open Classical in
private theorem solution_local (hFew : FewStatement) (hTw : TwistedStatement)
    (hGRH : ABCarmichael.GRHStatement) :
    ∃ C₁ U₀ X₀ : ℝ, 1 ≤ C₁ ∧ 0 ≤ U₀ ∧ ∀ X : ℝ, X₀ ≤ X →
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ X / 3 < p ∧ (p : ℝ) ≤ X) →
    ∀ D T η : ℝ, X ≤ D → 0 ≤ T → 0 < η → η ≤ 1 / 3 →
    10 ^ 4 * C₁ * (Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D * (1 + T))) ≤ η ^ 2 * P.card →
    ∀ (Q₀ : Finset ℕ) (k : ℕ), 1 ≤ k →
    (∀ q ∈ Q₀, q.Prime ∧ 0.55 * X < q ∧ (q : ℝ) < 0.95 * X) →
    12 * k * (k + Q₀.card) * Real.log X ≤ X →
    ∃ qs : Fin k → ℕ, Function.Injective qs ∧
      (∀ j, (qs j).Prime ∧ 0.55 * X < qs j ∧ (qs j : ℝ) < 0.95 * X ∧ qs j ∉ Q₀) ∧
      ∀ S : Finset (Σ f : ℕ, DirichletCharacter ℂ f), (∀ χ ∈ S, IsPrimCond D χ) →
        (∑ χ ∈ S.filter (fun χ => χ.1 ≠ 1 ∧ (0 : ℝ) ∈ exceptionalSet P T η χ),
            ∏ j, ‖(1 + χ.2 (qs j : ZMod χ.1)) / 2‖) +
          ∑ χ ∈ S, ∫ ω in exceptionalSet' P T η χ,
            ∏ j, ‖(1 + χ.2 (qs j : ZMod χ.1) * (((qs j : ℕ) : ℂ) ^ ((ω : ℂ) * Complex.I))) / 2‖ ≤
          9 / 2 * (3 * (2 + U₀) * X / (η ^ 2 * P.card * Real.log X)) * (0.77 : ℝ) ^ k :=
  correction_primes_of hFew hTw hGRH

end CarmichaelShort


open Classical in
theorem _root_.P2MRelease.sol_CarmichaelShort_correction_primes (hGRH : ABCarmichael.GRHStatement) :
    ∃ C₁ U₀ X₀ : ℝ, 1 ≤ C₁ ∧ 0 ≤ U₀ ∧ ∀ X : ℝ, X₀ ≤ X →
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ X / 3 < p ∧ (p : ℝ) ≤ X) →
    ∀ D T η : ℝ, X ≤ D → 0 ≤ T → 0 < η → η ≤ 1 / 3 →
    10 ^ 4 * C₁ * (Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D * (1 + T))) ≤ η ^ 2 * P.card →
    ∀ (Q₀ : Finset ℕ) (k : ℕ), 1 ≤ k →
    (∀ q ∈ Q₀, q.Prime ∧ 0.55 * X < q ∧ (q : ℝ) < 0.95 * X) →
    12 * k * (k + Q₀.card) * Real.log X ≤ X →
    ∃ qs : Fin k → ℕ, Function.Injective qs ∧
      (∀ j, (qs j).Prime ∧ 0.55 * X < qs j ∧ (qs j : ℝ) < 0.95 * X ∧ qs j ∉ Q₀) ∧
      ∀ S : Finset (Σ f : ℕ, DirichletCharacter ℂ f), (∀ χ ∈ S, IsPrimCond D χ) →
        (∑ χ ∈ S.filter (fun χ => χ.1 ≠ 1 ∧ (0 : ℝ) ∈ exceptionalSet P T η χ),
            ∏ j, ‖(1 + χ.2 (qs j : ZMod χ.1)) / 2‖) +
          ∑ χ ∈ S, ∫ ω in exceptionalSet' P T η χ,
            ∏ j, ‖(1 + χ.2 (qs j : ZMod χ.1) * (((qs j : ℕ) : ℂ) ^ ((ω : ℂ) * Complex.I))) / 2‖ ≤
          9 / 2 * (3 * (2 + U₀) * X / (η ^ 2 * P.card * Real.log X)) * (0.77 : ℝ) ^ k := by
  exact CarmichaelShort.correction_primes_of
    (by intro h; exact CarmichaelShort.few_exceptional_cells h)
    (by intro h u hu hs hp; exact CarmichaelShort.grh_prime_sum_twisted h u hu hs hp) hGRH
