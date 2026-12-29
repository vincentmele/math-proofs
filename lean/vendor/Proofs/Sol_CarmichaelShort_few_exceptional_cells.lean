/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `CarmichaelShort.few_exceptional_cells`, Prove2Me theorem d3e65c7e-56c0-5a7f-b9ff-7dbe99434515
  https://prove2.me/theorems/d3e65c7e-56c0-5a7f-b9ff-7dbe99434515
Submission cf95a4c0-0e42-4241-adfc-e0a468d3acf2 by vincentmele,
  submitted 2026-12-23 07:11 UTC, accepted 2026-12-23 07:13 UTC.
Statement by vincentmele, published 2026-12-22 21:23 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 07:13 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_CarmichaelShort_few_exceptional_cells`;
  47 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
import Theorems.Thm_CarmichaelShort_grh_prime_sum_twisted
set_option autoImplicit false

open Real Filter
open scoped Topology
open CarmichaelShort



namespace CarmichaelShort

/-! ### The weight `u₀` -/

private noncomputable def u0bump : ContDiffBump (2 / 3 : ℝ) := ⟨1 / 3, 2 / 5, by norm_num, by norm_num⟩

private noncomputable def u0 : ℝ → ℝ := fun x => u0bump x

private lemma u0_smooth : ContDiff ℝ (⊤ : ℕ∞) u0 := by
  exact u0bump.contDiff

private lemma u0_nonneg (x : ℝ) : 0 ≤ u0 x := u0bump.nonneg' x

private lemma u0_le_one (x : ℝ) : u0 x ≤ 1 := u0bump.le_one

private lemma u0_eq_one {x : ℝ} (h1 : 1 / 3 ≤ x) (h2 : x ≤ 1) : u0 x = 1 := by
  apply u0bump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
  show -(1 / 3 : ℝ) ≤ x - 2 / 3 ∧ x - 2 / 3 ≤ 1 / 3
  constructor <;> linarith

private lemma u0_tsupport : tsupport u0 = Metric.closedBall (2 / 3 : ℝ) (2 / 5) := by
  have := u0bump.tsupport_eq
  exact this

private lemma u0_compact : HasCompactSupport u0 := u0bump.hasCompactSupport

private lemma u0_tsupport_Icc : tsupport u0 ⊆ Set.Icc (4 / 15 : ℝ) (16 / 15) := by
  rw [u0_tsupport, Real.closedBall_eq_Icc]
  intro x hx
  constructor <;> linarith [hx.1, hx.2]

private lemma u0_tsupport_Ioo : tsupport u0 ⊆ Set.Ioo (1 / 4 : ℝ) 2 := by
  intro x hx
  have := u0_tsupport_Icc hx
  constructor <;> linarith [this.1, this.2]

private lemma u0_tsupport_pos : tsupport u0 ⊆ Set.Ioi 0 := by
  intro x hx
  have := u0_tsupport_Icc hx
  show (0 : ℝ) < x
  linarith [this.1]

private lemma u0_zero_of_gt {x : ℝ} (hx : 16 / 15 < x) : u0 x = 0 := by
  by_contra h
  have : x ∈ tsupport u0 := subset_tsupport _ h
  have := u0_tsupport_Icc this
  linarith [this.2]

private lemma u0_zero_of_lt {x : ℝ} (hx : x < 4 / 15) : u0 x = 0 := by
  by_contra h
  have : x ∈ tsupport u0 := subset_tsupport _ h
  have := u0_tsupport_Icc this
  linarith [this.1]

/-! ### Integration by parts -/

private lemma ibp_cpow (u : ℝ → ℝ) (hu : ContDiff ℝ 1 u) (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (hsupp : tsupport u ⊆ Set.Ioo a b) (s : ℂ) (hs : s ≠ -1) :
    ∫ x in a..b, (u x : ℂ) * (x : ℂ) ^ s =
      -(1 / (s + 1)) * ∫ x in a..b, ((deriv u x : ℝ) : ℂ) * (x : ℂ) ^ (s + 1) := by
  have hs1 : s + 1 ≠ 0 := by
    intro h; apply hs; linear_combination h
  have hua : u a = 0 := image_eq_zero_of_notMem_tsupport (fun h => (hsupp h).1.false)
  have hub : u b = 0 := image_eq_zero_of_notMem_tsupport (fun h => (hsupp h).2.false)
  have hmin : min a b = a := min_eq_left hab.le
  have hmax : max a b = b := max_eq_right hab.le
  have hcont : Continuous (deriv u) := hu.continuous_deriv_one
  have hxne : ∀ x ∈ Set.uIcc a b, x ≠ 0 := by
    intro x hx
    rw [Set.uIcc_of_le hab.le] at hx
    exact (lt_of_lt_of_le ha hx.1).ne'
  have key := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun x : ℝ => (u x : ℂ)) (u' := fun x : ℝ => ((deriv u x : ℝ) : ℂ))
    (v := fun x : ℝ => (x : ℂ) ^ (s + 1) / (s + 1)) (v' := fun x : ℝ => (x : ℂ) ^ s)
    (a := a) (b := b)
    (by exact (Complex.continuous_ofReal.comp hu.continuous).continuousOn)
    (by
      intro x hx
      exact (hasDerivAt_ofReal_cpow_const' (hxne x hx) hs).continuousAt.continuousWithinAt)
    (by
      intro x _
      exact ((hu.differentiable (by norm_num)).differentiableAt.hasDerivAt).ofReal_comp)
    (by
      intro x hx
      rw [hmin, hmax] at hx
      exact hasDerivAt_ofReal_cpow_const' (hxne x (by rw [Set.uIcc_of_le hab.le]; exact ⟨hx.1.le, hx.2.le⟩)) hs)
    ((Complex.continuous_ofReal.comp hcont).intervalIntegrable _ _)
    (by
      apply ContinuousOn.intervalIntegrable
      intro x hx
      exact (Complex.continuousAt_ofReal_cpow_const x s (Or.inr (hxne x hx))).continuousWithinAt)
  simp only [hua, hub, Complex.ofReal_zero, zero_mul, sub_zero, zero_sub] at key
  rw [key]
  have h2 : ∀ x : ℝ, ((deriv u x : ℝ) : ℂ) * ((x : ℂ) ^ (s + 1) / (s + 1)) =
      (((deriv u x : ℝ) : ℂ) * (x : ℂ) ^ (s + 1)) * (1 / (s + 1)) := by
    intro x; ring
  simp_rw [h2]
  rw [intervalIntegral.integral_mul_const]
  ring


private lemma integral_Ioi_eq_interval (g : ℝ → ℂ) (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (hg : ∀ x, x ∉ Set.Ioo a b → g x = 0) :
    ∫ x in Set.Ioi (0 : ℝ), g x = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab.le]
  apply MeasureTheory.setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioi
  · intro x hx; exact lt_trans ha hx.1
  · intro x hx
    apply hg
    intro h; exact hx.2 ⟨h.1, h.2.le⟩

private lemma cpow_ne_neg_one_re (r : ℝ) (t : ℝ) (hr : r ≠ -1) : (t : ℂ) * Complex.I + (r : ℂ) ≠ -1 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  exact hr this

private theorem mellin_decay (u : ℝ → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u) (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (hsupp : tsupport u ⊆ Set.Ioo a b) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ Δ : ℝ,
      ‖∫ v in Set.Ioi (0 : ℝ), (u v : ℂ) * ((v : ℂ) ^ ((Δ : ℂ) * Complex.I))‖ ≤ A / (1 + Δ ^ 2) := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by exact_mod_cast le_top)
  have hd : ContDiff ℝ (⊤ : ℕ∞) (deriv u) := (contDiff_infty_iff_deriv.mp hu).2
  have hd1 : ContDiff ℝ 1 (deriv u) := hd.of_le (by exact_mod_cast le_top)
  have hdd : Continuous (deriv (deriv u)) := hd1.continuous_deriv_one
  have hsupp' : tsupport (deriv u) ⊆ Set.Ioo a b := tsupport_deriv_subset.trans hsupp
  have hA : 0 ≤ ∫ x in a..b, |deriv (deriv u) x| * x ^ 2 :=
    intervalIntegral.integral_nonneg hab.le (fun x _ => mul_nonneg (abs_nonneg _) (by positivity))
  refine ⟨∫ x in a..b, |deriv (deriv u) x| * x ^ 2, hA, ?_⟩
  intro Δ
  have hs1 : (Δ : ℂ) * Complex.I ≠ -1 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  have hs2 : (Δ : ℂ) * Complex.I + 1 ≠ -1 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have e1 : ∫ v in Set.Ioi (0 : ℝ), (u v : ℂ) * ((v : ℂ) ^ ((Δ : ℂ) * Complex.I)) =
      ∫ x in a..b, (u x : ℂ) * ((x : ℂ) ^ ((Δ : ℂ) * Complex.I)) := by
    apply integral_Ioi_eq_interval _ a b ha hab
    intro x hx
    have : u x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hsupp h))
    simp [this]
  have h2 := ibp_cpow u hu1 a b ha hab hsupp ((Δ : ℂ) * Complex.I) hs1
  have h3 := ibp_cpow (deriv u) hd1 a b ha hab hsupp' ((Δ : ℂ) * Complex.I + 1) hs2
  rw [e1, h2, h3]
  set J : ℂ := ∫ x in a..b, ((deriv (deriv u) x : ℝ) : ℂ) * (x : ℂ) ^ ((Δ : ℂ) * Complex.I + 1 + 1)
    with hJdef
  have hJ : ‖J‖ ≤ ∫ x in a..b, |deriv (deriv u) x| * x ^ 2 := by
    refine (intervalIntegral.norm_integral_le_integral_norm hab.le).trans ?_
    apply le_of_eq
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hab.le] at hx
    have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
    simp [Real.rpow_two]
    norm_num
  have hn1 : ‖(Δ : ℂ) * Complex.I + 1‖ ^ 2 = 1 + Δ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hn2 : ‖(Δ : ℂ) * Complex.I + 1 + 1‖ ^ 2 = 4 + Δ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; norm_num; ring
  have hn1pos : 0 < ‖(Δ : ℂ) * Complex.I + 1‖ := by
    apply norm_pos_iff.mpr
    intro h
    have := congrArg Complex.re h
    simp at this
  have hn2pos : 0 < ‖(Δ : ℂ) * Complex.I + 1 + 1‖ := by
    apply norm_pos_iff.mpr
    intro h
    have := congrArg Complex.re h
    simp at this
  have hle : ‖(Δ : ℂ) * Complex.I + 1‖ ≤ ‖(Δ : ℂ) * Complex.I + 1 + 1‖ := by
    by_contra hcon
    push_neg at hcon
    nlinarith
  have hprod : 1 + Δ ^ 2 ≤ ‖(Δ : ℂ) * Complex.I + 1‖ * ‖(Δ : ℂ) * Complex.I + 1 + 1‖ := by
    nlinarith
  calc ‖-(1 / ((Δ : ℂ) * Complex.I + 1)) * (-(1 / ((Δ : ℂ) * Complex.I + 1 + 1)) * J)‖
      = (1 / ‖(Δ : ℂ) * Complex.I + 1‖) * ((1 / ‖(Δ : ℂ) * Complex.I + 1 + 1‖) * ‖J‖) := by
        simp [norm_mul, norm_neg, norm_div]
    _ ≤ (1 / ‖(Δ : ℂ) * Complex.I + 1‖) * ((1 / ‖(Δ : ℂ) * Complex.I + 1 + 1‖) *
          ∫ x in a..b, |deriv (deriv u) x| * x ^ 2) := by gcongr
    _ = (∫ x in a..b, |deriv (deriv u) x| * x ^ 2) /
          (‖(Δ : ℂ) * Complex.I + 1‖ * ‖(Δ : ℂ) * Complex.I + 1 + 1‖) := by
        field_simp
    _ ≤ (∫ x in a..b, |deriv (deriv u) x| * x ^ 2) / (1 + Δ ^ 2) :=
        div_le_div_of_nonneg_left hA (by positivity) hprod

/-- the main-term integral at `Δ = 0` -/
private lemma u0_mellin_zero :
    ‖∫ v in Set.Ioi (0 : ℝ), (u0 v : ℂ) * ((v : ℂ) ^ (((0 : ℝ) : ℂ) * Complex.I))‖ ≤ 7 / 4 := by
  have e1 : ∫ v in Set.Ioi (0 : ℝ), (u0 v : ℂ) * ((v : ℂ) ^ (((0 : ℝ) : ℂ) * Complex.I)) =
      ∫ x in (1 / 4 : ℝ)..2, (u0 x : ℂ) * ((x : ℂ) ^ (((0 : ℝ) : ℂ) * Complex.I)) := by
    apply integral_Ioi_eq_interval _ (1 / 4) 2 (by norm_num) (by norm_num)
    intro x hx
    have : u0 x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (u0_tsupport_Ioo h))
    simp [this]
  rw [e1]
  have := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun x : ℝ => (u0 x : ℂ) * ((x : ℂ) ^ (((0 : ℝ) : ℂ) * Complex.I)))
    (a := 1 / 4) (b := 2) (C := 1) (by
      intro x _
      simp only [Complex.ofReal_zero, zero_mul, Complex.cpow_zero, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
      rw [abs_of_nonneg (u0_nonneg x)]
      exact u0_le_one x)
  calc _ ≤ 1 * |(2 : ℝ) - 1 / 4| := this
    _ = 7 / 4 := by norm_num [abs_of_pos]

/-- sum of a separated family of decaying terms -/
private theorem sep_sum (A : ℝ) (hA : 0 ≤ A) (M : ℝ → ℝ) (hM0 : ∀ Δ, 0 ≤ M Δ)
    (hM : ∀ Δ, M Δ ≤ A / (1 + Δ ^ 2)) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ F : Finset ℝ, (∀ Δ ∈ F, 1 ≤ |Δ|) →
      (∀ Δ ∈ F, ∀ Δ' ∈ F, Δ ≠ Δ' → 1 ≤ |Δ - Δ'|) → ∑ Δ ∈ F, M Δ ≤ U := by
  have hsum : Summable (fun n : ℤ => 2 * A * (1 / (n : ℝ) ^ 2)) :=
    (Real.summable_one_div_int_pow.mpr (by norm_num)).mul_left _
  refine ⟨∑' n : ℤ, 2 * A * (1 / (n : ℝ) ^ 2), tsum_nonneg (fun n => by positivity), ?_⟩
  intro F h1 h2
  have hinj : Set.InjOn (fun Δ : ℝ => ⌊Δ⌋) (F : Set ℝ) := by
    intro x hx y hy hxy
    by_contra hne
    have := h2 x hx y hy hne
    have hx1 := Int.floor_le x
    have hx2 := Int.lt_floor_add_one x
    have hy1 := Int.floor_le y
    have hy2 := Int.lt_floor_add_one y
    simp only at hxy
    rw [hxy] at hx1 hx2
    have : |x - y| < 1 := by rw [abs_lt]; constructor <;> linarith
    linarith
  calc ∑ Δ ∈ F, M Δ ≤ ∑ Δ ∈ F, 2 * A * (1 / ((⌊Δ⌋ : ℤ) : ℝ) ^ 2) := by
        apply Finset.sum_le_sum
        intro Δ hΔ
        have hf : ⌊Δ⌋ ≠ 0 := by
          intro h0
          have hx1 := Int.floor_le Δ
          have hx2 := Int.lt_floor_add_one Δ
          rw [h0] at hx1 hx2
          have := h1 Δ hΔ
          simp at hx1 hx2
          rw [abs_of_nonneg hx1] at this
          linarith
        have hfpos : 0 < ((⌊Δ⌋ : ℤ) : ℝ) ^ 2 := by positivity
        have hle : ((⌊Δ⌋ : ℤ) : ℝ) ^ 2 ≤ 2 * (1 + Δ ^ 2) := by
          have hx1 := Int.floor_le Δ
          have hx2 := Int.lt_floor_add_one Δ
          have : |((⌊Δ⌋ : ℤ) : ℝ)| ≤ |Δ| + 1 := by
            rw [abs_le]
            constructor
            · rcases le_or_gt 0 Δ with h | h
              · have : (0 : ℝ) ≤ ⌊Δ⌋ := by exact_mod_cast Int.floor_nonneg.mpr h
                have := abs_nonneg Δ
                linarith
              · rw [abs_of_neg h]; linarith
            · rcases le_or_gt 0 Δ with h | h
              · rw [abs_of_nonneg h]; linarith
              · have := neg_abs_le Δ
                have := le_abs_self Δ
                linarith
          have habs : |((⌊Δ⌋ : ℤ) : ℝ)| ^ 2 ≤ (|Δ| + 1) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
          rw [sq_abs] at habs
          nlinarith [sq_abs Δ, abs_nonneg Δ, sq_nonneg (|Δ| - 1)]
        calc M Δ ≤ A / (1 + Δ ^ 2) := hM Δ
          _ ≤ 2 * A * (1 / ((⌊Δ⌋ : ℤ) : ℝ) ^ 2) := by
            rw [div_le_iff₀ (by positivity)]
            have : 2 * A * (1 / ((⌊Δ⌋ : ℤ) : ℝ) ^ 2) * (1 + Δ ^ 2) =
              A * (2 * (1 + Δ ^ 2) / ((⌊Δ⌋ : ℤ) : ℝ) ^ 2) := by ring
            rw [this]
            have : 1 ≤ 2 * (1 + Δ ^ 2) / ((⌊Δ⌋ : ℤ) : ℝ) ^ 2 := by
              rw [le_div_iff₀ hfpos]; linarith
            nlinarith
    _ = ∑ n ∈ F.image (fun Δ : ℝ => ⌊Δ⌋), 2 * A * (1 / (n : ℝ) ^ 2) := by
        rw [Finset.sum_image hinj]
    _ ≤ ∑' n : ℤ, 2 * A * (1 / (n : ℝ) ^ 2) :=
        Summable.sum_le_tsum _ (fun n _ => by positivity) hsum

end CarmichaelShort

namespace CarmichaelShort

open DirichletCharacter in
private noncomputable def prodChar (f f' : ℕ) (χ : DirichletCharacter ℂ f) (χ' : DirichletCharacter ℂ f') :
    DirichletCharacter ℂ (f * f') :=
  changeLevel (dvd_mul_right f f') χ * star (changeLevel (dvd_mul_left f' f) χ')

private lemma prodChar_apply (f f' : ℕ) (χ : DirichletCharacter ℂ f) (χ' : DirichletCharacter ℂ f') (n : ℕ) :
    prodChar f f' χ χ' (n : ZMod (f * f')) =
      χ (n : ZMod f) * (starRingEnd ℂ) (χ' (n : ZMod f')) := by
  unfold prodChar
  rw [MulChar.coeToFun_mul, Pi.mul_apply, MulChar.star_apply]
  by_cases h : Nat.Coprime n (f * f')
  · have hc : IsCoprime (n : ℤ) ((f * f' : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.mpr h
    have h1 := DirichletCharacter.changeLevel_eq_cast_of_dvd' (χ := χ) (hm := dvd_mul_right f f') hc
    have h2 := DirichletCharacter.changeLevel_eq_cast_of_dvd' (χ := χ') (hm := dvd_mul_left f' f) hc
    simp only [Int.cast_natCast] at h1 h2
    rw [h1, h2]
    rfl
  · have hnu : ¬ IsUnit (n : ZMod (f * f')) := by
      rw [ZMod.isUnit_iff_coprime]; exact h
    rw [MulChar.map_nonunit _ hnu, zero_mul]
    by_cases h1 : Nat.Coprime n f
    · by_cases h2 : Nat.Coprime n f'
      · exact absurd (Nat.Coprime.mul_right h1 h2) h
      · have : ¬ IsUnit (n : ZMod f') := by rw [ZMod.isUnit_iff_coprime]; exact h2
        rw [MulChar.map_nonunit _ this]; simp
    · have : ¬ IsUnit (n : ZMod f) := by rw [ZMod.isUnit_iff_coprime]; exact h1
      rw [MulChar.map_nonunit _ this]; simp

private lemma prodChar_eq_one_of_eq (f : ℕ) [NeZero f] (χ χ' : DirichletCharacter ℂ f) (h : χ = χ') :
    prodChar f f χ χ' = 1 := by
  subst h
  haveI : NeZero (f * f) := ⟨mul_ne_zero (NeZero.ne f) (NeZero.ne f)⟩
  unfold prodChar
  rw [MulChar.star_eq_inv]
  exact mul_inv_cancel _

private lemma eq_of_prodChar_eq_one (f f' : ℕ) [NeZero f] [NeZero f'] (χ : DirichletCharacter ℂ f)
    (χ' : DirichletCharacter ℂ f') (hχ : χ.IsPrimitive) (hχ' : χ'.IsPrimitive)
    (h : prodChar f f' χ χ' = 1) : f = f' ∧ HEq χ χ' := by
  haveI : NeZero (f * f') := ⟨mul_ne_zero (NeZero.ne f) (NeZero.ne f')⟩
  unfold prodChar at h
  rw [MulChar.star_eq_inv] at h
  have hmain := mul_inv_eq_one.mp h
  have h1 := DirichletCharacter.conductor_changeLevel (χ := χ) (hm := dvd_mul_right f f')
  have h2 := DirichletCharacter.conductor_changeLevel (χ := χ') (hm := dvd_mul_left f' f)
  rw [hmain] at h1
  have hf : f = f' := by
    have e1 : χ.conductor = f := hχ
    have e2 : χ'.conductor = f' := hχ'
    omega
  refine ⟨hf, ?_⟩
  subst hf
  exact heq_of_eq (DirichletCharacter.changeLevel_injective (dvd_mul_right f f) hmain)

private lemma sigma_pair (c c' : Σ f : ℕ, DirichletCharacter ℂ f) (hc : 1 ≤ c.1) (hc' : 1 ≤ c'.1)
    (hp : c.2.IsPrimitive) (hp' : c'.2.IsPrimitive) :
    ∃ ψ : DirichletCharacter ℂ (c.1 * c'.1),
      (∀ n : ℕ, ψ (n : ZMod (c.1 * c'.1)) = c.2 (n : ZMod c.1) * (starRingEnd ℂ) (c'.2 (n : ZMod c'.1))) ∧
      (c = c' → ψ = 1) ∧ (ψ = 1 → c = c') := by
  obtain ⟨f, χ⟩ := c
  obtain ⟨f', χ'⟩ := c'
  dsimp only at hc hc' hp hp' ⊢
  haveI : NeZero f := ⟨by omega⟩
  haveI : NeZero f' := ⟨by omega⟩
  refine ⟨prodChar f f' χ χ', fun n => prodChar_apply f f' χ χ' n, ?_, ?_⟩
  · intro h
    rw [Sigma.mk.inj_iff] at h
    obtain ⟨rfl, h2⟩ := h
    exact prodChar_eq_one_of_eq f χ χ' (eq_of_heq h2)
  · intro h
    obtain ⟨hf, hh⟩ := eq_of_prodChar_eq_one f f' χ χ' hp hp' h
    subst hf
    rw [eq_of_heq hh]

end CarmichaelShort


namespace CarmichaelShort

/-- the statement of Lemma 2.2 for `u₀` with constant `C` -/
private def L22 (C : ℝ) : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (Δ Y : ℝ), Real.exp 4 ≤ Y →
      ‖(∑' p : Nat.Primes, ((u0 ((p : ℝ) / Y) * Real.log p : ℝ) : ℂ) * χ ((p : ℕ) : ZMod q) *
            (((p : ℕ) : ℂ) ^ ((Δ : ℂ) * Complex.I))) -
          (if χ = 1 then
              (∫ v in Set.Ioi (0 : ℝ), (u0 v : ℂ) * ((v : ℂ) ^ ((Δ : ℂ) * Complex.I))) *
                ((Y : ℂ) ^ (1 + (Δ : ℂ) * Complex.I))
            else 0)‖ ≤
        C * Real.sqrt Y * (Real.log Y) ^ 2 * Real.log (3 * q * (1 + |Δ|))

private lemma L22_mono (C C' : ℝ) (h : C ≤ C') (hL : L22 C) : L22 C' := by
  intro q _ χ Δ Y hY
  refine (hL q χ Δ Y hY).trans ?_
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hlog : 0 ≤ Real.log (3 * q * (1 + |Δ|)) :=
    Real.log_nonneg (by nlinarith [abs_nonneg Δ])
  have : 0 ≤ Real.sqrt Y * (Real.log Y) ^ 2 * Real.log (3 * q * (1 + |Δ|)) := by positivity
  nlinarith

/-- the finite set of primes up to `2X` -/
private noncomputable def primesUpTo (X : ℝ) : Finset ℕ := (Finset.range (⌈2 * X⌉₊ + 1)).filter Nat.Prime

private lemma tsum_primes_eq (g : ℕ → ℂ) (B : ℕ) (hg : ∀ p, B < p → g p = 0) :
    ∑' p : Nat.Primes, g p = ∑ p ∈ (Finset.range (B + 1)).filter Nat.Prime, g p := by
  have h1 : ∑' p : Nat.Primes, g p = ∑' p : ({p : ℕ | p.Prime} : Set ℕ), g p := rfl
  rw [h1, tsum_subtype ({p : ℕ | p.Prime} : Set ℕ) g]
  refine (tsum_eq_sum (s := Finset.range (B + 1)) ?_).trans ?_
  · intro p hp
    have : B < p := by simpa using hp
    simp [Set.indicator_apply, hg p this]
  · rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    simp [Set.indicator_apply]

private lemma u0_div_zero (X : ℝ) (hX : 0 < X) (p : ℕ) (hp : ⌈2 * X⌉₊ < p) : u0 ((p : ℝ) / X) = 0 := by
  apply u0_zero_of_gt
  have h1 : 2 * X < p := lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hp)
  rw [lt_div_iff₀ hX]
  nlinarith

private lemma cpow_mul_conj (x a b : ℝ) (hx : 0 < x) :
    (x : ℂ) ^ ((a : ℂ) * Complex.I) * (starRingEnd ℂ) ((x : ℂ) ^ ((b : ℂ) * Complex.I)) =
      (x : ℂ) ^ (((a - b : ℝ) : ℂ) * Complex.I) := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  simp only [Complex.cpow_def_of_ne_zero hx0]
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  rw [← Complex.ofReal_log hx.le]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

private lemma asym (K : ℝ) : ∃ X₁ : ℝ, 1 ≤ X₁ ∧ ∀ X : ℝ, X₁ ≤ X →
    K * (Real.sqrt X * (Real.log X) ^ 2) ≤ X / 4 := by
  refine ⟨max 1 ((256 * |K| + 1) ^ 4), le_max_left _ _, ?_⟩
  intro X hX
  have hX1 : 1 ≤ X := le_trans (le_max_left _ _) hX
  have hX0 : 0 < X := by linarith
  have hXK : (256 * |K| + 1) ^ 4 ≤ X := le_trans (le_max_right _ _) hX
  set r := X ^ ((1 : ℝ) / 4) with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg hX0.le _
  have h4 : ((256 * |K| + 1) ^ 4) ^ ((1 : ℝ) / 4) = 256 * |K| + 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hr_ge : 256 * |K| + 1 ≤ r := by
    have := Real.rpow_le_rpow (by positivity) hXK (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    rwa [h4] at this
  have hlog : Real.log X ≤ 8 * X ^ ((1 : ℝ) / 8) := by
    have := Real.log_le_rpow_div hX0.le (show (0 : ℝ) < 1 / 8 by norm_num)
    have e : X ^ ((1 : ℝ) / 8) / (1 / 8) = 8 * X ^ ((1 : ℝ) / 8) := by ring
    linarith
  have hlog0 : 0 ≤ Real.log X := Real.log_nonneg hX1
  have hlog2 : (Real.log X) ^ 2 ≤ 64 * r := by
    have h1 : (Real.log X) ^ 2 ≤ (8 * X ^ ((1 : ℝ) / 8)) ^ 2 := pow_le_pow_left₀ hlog0 hlog 2
    have e : (X ^ ((1 : ℝ) / 8)) ^ 2 = r := by
      rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; norm_num
    nlinarith [e]
  have hr2 : r ^ 2 = Real.sqrt X := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hX0.le, Real.sqrt_eq_rpow]; norm_num
  have hX' : X = Real.sqrt X * r ^ 2 := by rw [hr2, Real.mul_self_sqrt hX0.le]
  have hs0 : 0 ≤ Real.sqrt X := Real.sqrt_nonneg X
  calc K * (Real.sqrt X * (Real.log X) ^ 2)
      ≤ |K| * (Real.sqrt X * (Real.log X) ^ 2) :=
        mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
    _ ≤ |K| * (Real.sqrt X * (64 * r)) := by gcongr
    _ ≤ X / 4 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr (show 64 * |K| ≤ r / 4 by linarith))
          (mul_nonneg hs0 hr0)]

end CarmichaelShort

namespace CarmichaelShort

open scoped Classical

private noncomputable def acell (c : (Σ f : ℕ, DirichletCharacter ℂ f) × ℝ) (p : ℕ) : ℂ :=
  c.1.2 (p : ZMod c.1.1) * ((p : ℂ) ^ ((c.2 : ℂ) * Complex.I))

private noncomputable def Gram (X : ℝ) (c c' : (Σ f : ℕ, DirichletCharacter ℂ f) × ℝ) : ℂ :=
  ∑ p ∈ primesUpTo X, ((u0 ((p : ℝ) / X) * Real.log p : ℝ) : ℂ) * acell c p *
    (starRingEnd ℂ) (acell c' p)

private noncomputable def Mval (Δ : ℝ) : ℝ :=
  ‖∫ v in Set.Ioi (0 : ℝ), (u0 v : ℂ) * ((v : ℂ) ^ ((Δ : ℂ) * Complex.I))‖

private lemma pair_bound (C₁ : ℝ) (hC₁ : 0 ≤ C₁) (hL : L22 C₁) (X D T : ℝ) (hX : Real.exp 4 ≤ X)
    (hD : X ≤ D) (hT : 0 ≤ T)
    (c c' : (Σ f : ℕ, DirichletCharacter ℂ f) × ℝ) (hc : IsPrimCond D c.1) (hc' : IsPrimCond D c'.1)
    (hω : |c.2| ≤ T) (hω' : |c'.2| ≤ T) :
    ‖Gram X c c' - (if c.1 = c'.1 then
        (∫ v in Set.Ioi (0 : ℝ), (u0 v : ℂ) * ((v : ℂ) ^ (((c.2 - c'.2 : ℝ) : ℂ) * Complex.I))) *
          ((X : ℂ) ^ (1 + ((c.2 - c'.2 : ℝ) : ℂ) * Complex.I)) else 0)‖ ≤
      C₁ * Real.sqrt X * (Real.log X) ^ 2 * (2 * Real.log (3 * D * (1 + T))) := by
  obtain ⟨ψ, hψ, h1, h2⟩ := sigma_pair c.1 c'.1 hc.1 hc'.1 hc.2.2 hc'.2.2
  haveI : NeZero (c.1.1 * c'.1.1) :=
    ⟨mul_ne_zero (by have := hc.1; omega) (by have := hc'.1; omega)⟩
  have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos 4) hX
  have key := hL (c.1.1 * c'.1.1) ψ (c.2 - c'.2) X hX
  have hg : ∀ p : ℕ, ⌈2 * X⌉₊ < p →
      ((u0 ((p : ℝ) / X) * Real.log p : ℝ) : ℂ) * ψ (p : ZMod (c.1.1 * c'.1.1)) *
        ((p : ℂ) ^ (((c.2 - c'.2 : ℝ) : ℂ) * Complex.I)) = 0 := by
    intro p hp
    simp [u0_div_zero X hX0 p hp]
  have hsum : Gram X c c' = ∑ p ∈ (Finset.range (⌈2 * X⌉₊ + 1)).filter Nat.Prime,
      ((u0 ((p : ℝ) / X) * Real.log p : ℝ) : ℂ) * ψ (p : ZMod (c.1.1 * c'.1.1)) *
        ((p : ℂ) ^ (((c.2 - c'.2 : ℝ) : ℂ) * Complex.I)) := by
    unfold Gram primesUpTo
    apply Finset.sum_congr rfl
    intro p hp
    have hpp : 0 < (p : ℝ) := by
      have := (Finset.mem_filter.mp hp).2.pos
      exact_mod_cast this
    rw [hψ p]
    unfold acell
    rw [map_mul]
    have := cpow_mul_conj (p : ℝ) c.2 c'.2 hpp
    simp only [Complex.ofReal_natCast] at this
    rw [← this]
    ring
  have e : (∑' p : Nat.Primes, ((u0 (((p : ℕ) : ℝ) / X) * Real.log ((p : ℕ) : ℝ) : ℝ) : ℂ) *
        ψ ((p : ℕ) : ZMod (c.1.1 * c'.1.1)) *
          (((p : ℕ) : ℂ) ^ (((c.2 - c'.2 : ℝ) : ℂ) * Complex.I))) = Gram X c c' :=
    (tsum_primes_eq (fun p : ℕ => ((u0 ((p : ℝ) / X) * Real.log p : ℝ) : ℂ) *
        ψ (p : ZMod (c.1.1 * c'.1.1)) *
          ((p : ℂ) ^ (((c.2 - c'.2 : ℝ) : ℂ) * Complex.I))) ⌈2 * X⌉₊ hg).trans hsum.symm
  have hif : (if ψ = 1 then
        (∫ v in Set.Ioi (0 : ℝ), (u0 v : ℂ) * ((v : ℂ) ^ (((c.2 - c'.2 : ℝ) : ℂ) * Complex.I))) *
          ((X : ℂ) ^ (1 + ((c.2 - c'.2 : ℝ) : ℂ) * Complex.I)) else 0) =
      (if c.1 = c'.1 then
        (∫ v in Set.Ioi (0 : ℝ), (u0 v : ℂ) * ((v : ℂ) ^ (((c.2 - c'.2 : ℝ) : ℂ) * Complex.I))) *
          ((X : ℂ) ^ (1 + ((c.2 - c'.2 : ℝ) : ℂ) * Complex.I)) else 0) := by
    by_cases h : c.1 = c'.1
    · rw [if_pos h, if_pos (h1 h)]
    · rw [if_neg h, if_neg (fun h' => h (h2 h'))]
  -- the logarithm
  have hf1 : (1 : ℝ) ≤ c.1.1 := by exact_mod_cast hc.1
  have hf1' : (1 : ℝ) ≤ c'.1.1 := by exact_mod_cast hc'.1
  have hf2 : (c.1.1 : ℝ) ≤ D := hc.2.1
  have hf2' : (c'.1.1 : ℝ) ≤ D := hc'.2.1
  have hD1 : 1 ≤ D := by
    have := Real.add_one_le_exp (4 : ℝ)
    linarith
  have hΔ : |c.2 - c'.2| ≤ 2 * T := by
    have := abs_sub (c.2) (c'.2)
    linarith
  have hlogle : Real.log (3 * (((c.1.1 * c'.1.1 : ℕ)) : ℝ) * (1 + |c.2 - c'.2|)) ≤
      2 * Real.log (3 * D * (1 + T)) := by
    have hpos : 0 < 3 * (((c.1.1 * c'.1.1 : ℕ)) : ℝ) * (1 + |c.2 - c'.2|) := by
      push_cast
      positivity
    have hle : 3 * (((c.1.1 * c'.1.1 : ℕ)) : ℝ) * (1 + |c.2 - c'.2|) ≤ (3 * D * (1 + T)) ^ 2 := by
      push_cast
      have h3 : (c.1.1 : ℝ) * c'.1.1 ≤ D * D := mul_le_mul hf2 hf2' (by linarith) (by linarith)
      have h4 : 1 + |c.2 - c'.2| ≤ (1 + T) ^ 2 := by nlinarith [sq_nonneg T]
      calc 3 * ((c.1.1 : ℝ) * c'.1.1) * (1 + |c.2 - c'.2|) ≤ 3 * (D * D) * (1 + T) ^ 2 := by
            gcongr
        _ ≤ (3 * D * (1 + T)) ^ 2 := by nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ D) (by linarith : (0:ℝ) ≤ D)) (sq_nonneg (1 + T))]
    calc _ ≤ Real.log ((3 * D * (1 + T)) ^ 2) := Real.log_le_log hpos hle
      _ = 2 * Real.log (3 * D * (1 + T)) := by rw [Real.log_pow]; norm_num
  calc _ = ‖(∑' p : Nat.Primes, ((u0 (((p : ℕ) : ℝ) / X) * Real.log ((p : ℕ) : ℝ) : ℝ) : ℂ) *
        ψ ((p : ℕ) : ZMod (c.1.1 * c'.1.1)) *
          (((p : ℕ) : ℂ) ^ (((c.2 - c'.2 : ℝ) : ℂ) * Complex.I))) -
        (if ψ = 1 then
        (∫ v in Set.Ioi (0 : ℝ), (u0 v : ℂ) * ((v : ℂ) ^ (((c.2 - c'.2 : ℝ) : ℂ) * Complex.I))) *
          ((X : ℂ) ^ (1 + ((c.2 - c'.2 : ℝ) : ℂ) * Complex.I)) else 0)‖ := by
        rw [e, hif]
    _ ≤ _ := key
    _ ≤ _ := by
        have h0 : 0 ≤ C₁ * Real.sqrt X * (Real.log X) ^ 2 := by positivity
        exact mul_le_mul_of_nonneg_left hlogle h0

private lemma pair_bound' (C₁ : ℝ) (hC₁ : 0 ≤ C₁) (hL : L22 C₁) (X D T : ℝ) (hX : Real.exp 4 ≤ X)
    (hD : X ≤ D) (hT : 0 ≤ T)
    (c c' : (Σ f : ℕ, DirichletCharacter ℂ f) × ℝ) (hc : IsPrimCond D c.1) (hc' : IsPrimCond D c'.1)
    (hω : |c.2| ≤ T) (hω' : |c'.2| ≤ T) :
    ‖Gram X c c'‖ ≤ (if c.1 = c'.1 then X * Mval (c.2 - c'.2) else 0) +
      2 * (C₁ * (Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D * (1 + T)))) := by
  have h := pair_bound C₁ hC₁ hL X D T hX hD hT c c' hc hc' hω hω'
  have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos 4) hX
  set I : ℂ := (if c.1 = c'.1 then
        (∫ v in Set.Ioi (0 : ℝ), (u0 v : ℂ) * ((v : ℂ) ^ (((c.2 - c'.2 : ℝ) : ℂ) * Complex.I))) *
          ((X : ℂ) ^ (1 + ((c.2 - c'.2 : ℝ) : ℂ) * Complex.I)) else 0) with hI
  have hI' : ‖I‖ = (if c.1 = c'.1 then X * Mval (c.2 - c'.2) else 0) := by
    by_cases hh : c.1 = c'.1
    · rw [hI, if_pos hh, if_pos hh, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX0]
      simp [Mval]
      ring
    · rw [hI, if_neg hh, if_neg hh]; simp
  calc ‖Gram X c c'‖ = ‖(Gram X c c' - I) + I‖ := by rw [sub_add_cancel]
    _ ≤ ‖Gram X c c' - I‖ + ‖I‖ := norm_add_le _ _
    _ ≤ _ := by
        rw [hI']
        linarith

private lemma G2 (C : ℝ) (hL : L22 C) : ∃ X₁ : ℝ, Real.exp 4 ≤ X₁ ∧ ∀ X : ℝ, X₁ ≤ X →
    ∑ p ∈ primesUpTo X, u0 ((p : ℝ) / X) * Real.log p ≤ 2 * X := by
  obtain ⟨X₂, h1, h2⟩ := asym (|C| * Real.log 3)
  refine ⟨max X₂ (Real.exp 4), le_max_right _ _, ?_⟩
  intro X hX
  have hXe : Real.exp 4 ≤ X := le_trans (le_max_right _ _) hX
  have hX2 : X₂ ≤ X := le_trans (le_max_left _ _) hX
  have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos 4) hXe
  have key := hL 1 (1 : DirichletCharacter ℂ 1) 0 X hXe
  set S : ℝ := ∑ p ∈ primesUpTo X, u0 ((p : ℝ) / X) * Real.log p with hS
  have hg : ∀ p : ℕ, ⌈2 * X⌉₊ < p →
      ((u0 ((p : ℝ) / X) * Real.log p : ℝ) : ℂ) * (1 : DirichletCharacter ℂ 1) (p : ZMod 1) *
        ((p : ℂ) ^ (((0 : ℝ) : ℂ) * Complex.I)) = 0 := by
    intro p hp
    simp [u0_div_zero X hX0 p hp]
  have hone : ∀ p : ℕ, (1 : DirichletCharacter ℂ 1) (p : ZMod 1) = 1 := fun p =>
    MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr (Nat.coprime_one_right _))
  have e : (∑' p : Nat.Primes, ((u0 (((p : ℕ) : ℝ) / X) * Real.log ((p : ℕ) : ℝ) : ℝ) : ℂ) *
        (1 : DirichletCharacter ℂ 1) ((p : ℕ) : ZMod 1) *
          (((p : ℕ) : ℂ) ^ (((0 : ℝ) : ℂ) * Complex.I))) = (S : ℂ) := by
    refine (tsum_primes_eq (fun p : ℕ => ((u0 ((p : ℝ) / X) * Real.log p : ℝ) : ℂ) *
        (1 : DirichletCharacter ℂ 1) (p : ZMod 1) *
          ((p : ℂ) ^ (((0 : ℝ) : ℂ) * Complex.I))) ⌈2 * X⌉₊ hg).trans ?_
    rw [hS]
    push_cast
    apply Finset.sum_congr rfl
    intro p _
    rw [hone p]
    simp
  rw [e, if_pos rfl] at key
  have hM := u0_mellin_zero
  have hnorm : ‖(∫ v in Set.Ioi (0 : ℝ), (u0 v : ℂ) * ((v : ℂ) ^ (((0 : ℝ) : ℂ) * Complex.I))) *
      ((X : ℂ) ^ (1 + ((0 : ℝ) : ℂ) * Complex.I))‖ ≤ 7 / 4 * X := by
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX0]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero, Real.rpow_one]
    nlinarith
  have hS0 : S = ‖(S : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    exact Finset.sum_nonneg (fun p _ => mul_nonneg (u0_nonneg _) (Real.log_natCast_nonneg p))
  have htri : ‖(S : ℂ)‖ ≤ ‖(S : ℂ) - (∫ v in Set.Ioi (0 : ℝ), (u0 v : ℂ) *
        ((v : ℂ) ^ (((0 : ℝ) : ℂ) * Complex.I))) * ((X : ℂ) ^ (1 + ((0 : ℝ) : ℂ) * Complex.I))‖ +
      ‖(∫ v in Set.Ioi (0 : ℝ), (u0 v : ℂ) * ((v : ℂ) ^ (((0 : ℝ) : ℂ) * Complex.I))) *
        ((X : ℂ) ^ (1 + ((0 : ℝ) : ℂ) * Complex.I))‖ := by
    calc ‖(S : ℂ)‖ = ‖((S : ℂ) - _) + _‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  have hlog3 : Real.log (3 * ((1 : ℕ) : ℝ) * (1 + |(0 : ℝ)|)) = Real.log 3 := by simp
  rw [hlog3] at key
  have hh := h2 X hX2
  have hCle : C * Real.sqrt X * (Real.log X) ^ 2 * Real.log 3 ≤ X / 4 := by
    have h3 : 0 ≤ Real.sqrt X * (Real.log X) ^ 2 := by positivity
    have h4 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have h5 : C * Real.log 3 ≤ |C| * Real.log 3 := mul_le_mul_of_nonneg_right (le_abs_self C) h4
    nlinarith [mul_le_mul_of_nonneg_right h5 h3]
  linarith

end CarmichaelShort

namespace CarmichaelShort

open scoped Classical

private lemma cs_gram {ι : Type*} (s : Finset ι) (a : ι → ℕ → ℂ) (P pr : Finset ℕ) (hPpr : P ⊆ pr)
    (W : ℕ → ℝ) (L : ℝ) (hW0 : ∀ p ∈ pr, 0 ≤ W p) (hWL : ∀ p ∈ P, L ≤ W p) (hL : 0 < L) :
    L * (∑ c ∈ s, ‖∑ p ∈ P, a c p‖) ^ 2 ≤
      (P.card : ℝ) * ∑ c ∈ s, ∑ c' ∈ s,
        ‖∑ p ∈ pr, (W p : ℂ) * a c p * (starRingEnd ℂ) (a c' p)‖ := by
  set sc : ι → ℂ := fun c => ∑ p ∈ P, a c p with hsc
  set z : ι → ℂ := fun c => if sc c = 0 then 1 else (starRingEnd ℂ) (sc c) / ((‖sc c‖ : ℝ) : ℂ)
    with hz
  have hz1 : ∀ c, ‖z c‖ = 1 := by
    intro c
    by_cases h : sc c = 0
    · simp [hz, h]
    · have hn : 0 < ‖sc c‖ := norm_pos_iff.mpr h
      simp only [hz, if_neg h, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn,
        RCLike.norm_conj]
      exact div_self hn.ne'
  have hzs : ∀ c, z c * sc c = ((‖sc c‖ : ℝ) : ℂ) := by
    intro c
    by_cases h : sc c = 0
    · simp [hz, h]
    · have hn : (((‖sc c‖ : ℝ)) : ℂ) ≠ 0 := by
        exact_mod_cast (norm_pos_iff.mpr h).ne'
      simp only [hz, if_neg h]
      rw [div_mul_eq_mul_div, Complex.conj_mul', div_eq_iff hn]
      push_cast
      ring
  set F : ℕ → ℂ := fun p => ∑ c ∈ s, z c * a c p with hF
  have h1 : (∑ c ∈ s, ‖sc c‖) ≤ ∑ p ∈ P, ‖F p‖ := by
    have e : ((∑ c ∈ s, ‖sc c‖ : ℝ) : ℂ) = ∑ p ∈ P, F p := by
      push_cast
      calc ∑ c ∈ s, ((‖sc c‖ : ℝ) : ℂ) = ∑ c ∈ s, z c * sc c :=
            Finset.sum_congr rfl (fun c _ => (hzs c).symm)
        _ = ∑ c ∈ s, ∑ p ∈ P, z c * a c p := by
            apply Finset.sum_congr rfl; intro c _; rw [hsc, Finset.mul_sum]
        _ = ∑ p ∈ P, ∑ c ∈ s, z c * a c p := Finset.sum_comm
    calc (∑ c ∈ s, ‖sc c‖) = ‖((∑ c ∈ s, ‖sc c‖ : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
          exact Finset.sum_nonneg (fun c _ => norm_nonneg _)
      _ = ‖∑ p ∈ P, F p‖ := by rw [e]
      _ ≤ ∑ p ∈ P, ‖F p‖ := norm_sum_le _ _
  have h0 : 0 ≤ ∑ c ∈ s, ‖sc c‖ := Finset.sum_nonneg (fun c _ => norm_nonneg _)
  have h2 : (∑ p ∈ P, ‖F p‖) ^ 2 ≤ (P.card : ℝ) * ∑ p ∈ P, ‖F p‖ ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have h3 : L * ∑ p ∈ P, ‖F p‖ ^ 2 ≤ ∑ p ∈ pr, W p * ‖F p‖ ^ 2 := by
    calc L * ∑ p ∈ P, ‖F p‖ ^ 2 = ∑ p ∈ P, L * ‖F p‖ ^ 2 := by rw [Finset.mul_sum]
      _ ≤ ∑ p ∈ P, W p * ‖F p‖ ^ 2 :=
          Finset.sum_le_sum (fun p hp => mul_le_mul_of_nonneg_right (hWL p hp) (by positivity))
      _ ≤ ∑ p ∈ pr, W p * ‖F p‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hPpr
            (fun p hp _ => mul_nonneg (hW0 p hp) (by positivity))
  have hid : ((∑ p ∈ pr, W p * ‖F p‖ ^ 2 : ℝ) : ℂ) =
      ∑ c ∈ s, ∑ c' ∈ s, z c * (starRingEnd ℂ) (z c') *
        ∑ p ∈ pr, (W p : ℂ) * a c p * (starRingEnd ℂ) (a c' p) := by
    have e1 : ∀ p, ((‖F p‖ : ℝ) : ℂ) ^ 2 =
        ∑ c ∈ s, ∑ c' ∈ s, (z c * a c p) * (starRingEnd ℂ) (z c' * a c' p) := by
      intro p
      have : ((‖F p‖ : ℝ) : ℂ) ^ 2 = F p * (starRingEnd ℂ) (F p) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
      rw [this, hF]
      simp only []
      rw [map_sum, Finset.sum_mul_sum]
    have step1 : ∀ p ∈ pr, (W p : ℂ) * ((‖F p‖ : ℝ) : ℂ) ^ 2 =
        ∑ c ∈ s, ∑ c' ∈ s, (W p : ℂ) * ((z c * a c p) * (starRingEnd ℂ) (z c' * a c' p)) := by
      intro p _
      rw [e1 p, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun c _ => by rw [Finset.mul_sum])
    push_cast
    rw [Finset.sum_congr rfl step1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun c' _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    simp only [map_mul]
    ring
  have h4 : ∑ p ∈ pr, W p * ‖F p‖ ^ 2 ≤ ∑ c ∈ s, ∑ c' ∈ s,
      ‖∑ p ∈ pr, (W p : ℂ) * a c p * (starRingEnd ℂ) (a c' p)‖ := by
    have hnn : 0 ≤ ∑ p ∈ pr, W p * ‖F p‖ ^ 2 :=
      Finset.sum_nonneg (fun p hp => mul_nonneg (hW0 p hp) (by positivity))
    calc ∑ p ∈ pr, W p * ‖F p‖ ^ 2 = ‖((∑ p ∈ pr, W p * ‖F p‖ ^ 2 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
      _ = ‖∑ c ∈ s, ∑ c' ∈ s, z c * (starRingEnd ℂ) (z c') *
            ∑ p ∈ pr, (W p : ℂ) * a c p * (starRingEnd ℂ) (a c' p)‖ := by rw [hid]
      _ ≤ ∑ c ∈ s, ‖∑ c' ∈ s, z c * (starRingEnd ℂ) (z c') *
            ∑ p ∈ pr, (W p : ℂ) * a c p * (starRingEnd ℂ) (a c' p)‖ := norm_sum_le _ _
      _ ≤ ∑ c ∈ s, ∑ c' ∈ s, ‖z c * (starRingEnd ℂ) (z c') *
            ∑ p ∈ pr, (W p : ℂ) * a c p * (starRingEnd ℂ) (a c' p)‖ :=
          Finset.sum_le_sum (fun c _ => norm_sum_le _ _)
      _ = ∑ c ∈ s, ∑ c' ∈ s, ‖∑ p ∈ pr, (W p : ℂ) * a c p * (starRingEnd ℂ) (a c' p)‖ := by
          apply Finset.sum_congr rfl; intro c _
          apply Finset.sum_congr rfl; intro c' _
          rw [norm_mul, norm_mul, hz1, RCLike.norm_conj, hz1]; ring
  have hsq : (∑ c ∈ s, ‖sc c‖) ^ 2 ≤ (∑ p ∈ P, ‖F p‖) ^ 2 := pow_le_pow_left₀ h0 h1 2
  have hcard : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
  calc L * (∑ c ∈ s, ‖∑ p ∈ P, a c p‖) ^ 2 ≤ L * (∑ p ∈ P, ‖F p‖) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq hL.le
    _ ≤ L * ((P.card : ℝ) * ∑ p ∈ P, ‖F p‖ ^ 2) := mul_le_mul_of_nonneg_left h2 hL.le
    _ = (P.card : ℝ) * (L * ∑ p ∈ P, ‖F p‖ ^ 2) := by ring
    _ ≤ (P.card : ℝ) * ∑ p ∈ pr, W p * ‖F p‖ ^ 2 := mul_le_mul_of_nonneg_left h3 hcard
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 hcard

end CarmichaelShort

namespace CarmichaelShort

open scoped Classical

private lemma acell_norm_le (c : (Σ f : ℕ, DirichletCharacter ℂ f) × ℝ) (p : ℕ) (hp : 0 < p) :
    ‖acell c p‖ ≤ 1 := by
  unfold acell
  rw [norm_mul]
  have h1 : ‖c.1.2 (p : ZMod c.1.1)‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
  have h2 : ‖(p : ℂ) ^ ((c.2 : ℂ) * Complex.I)‖ = 1 := by
    have : ((p : ℝ) : ℂ) = (p : ℂ) := Complex.ofReal_natCast p
    rw [← this, Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hp)]
    simp
  rw [h2, mul_one]
  exact h1

private lemma gram_diag (X : ℝ) (hG2 : ∑ p ∈ primesUpTo X, u0 ((p : ℝ) / X) * Real.log p ≤ 2 * X)
    (c : (Σ f : ℕ, DirichletCharacter ℂ f) × ℝ) : ‖Gram X c c‖ ≤ 2 * X := by
  unfold Gram
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ hG2
  apply Finset.sum_le_sum
  intro p hp
  have hpp : 0 < p := (Finset.mem_filter.mp hp).2.pos
  have hW : 0 ≤ u0 ((p : ℝ) / X) * Real.log p := mul_nonneg (u0_nonneg _) (Real.log_natCast_nonneg p)
  have ha := acell_norm_le c p hpp
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hW, RCLike.norm_conj]
  have h0 : 0 ≤ ‖acell c p‖ := norm_nonneg _
  calc u0 ((p : ℝ) / X) * Real.log p * ‖acell c p‖ * ‖acell c p‖
      ≤ u0 ((p : ℝ) / X) * Real.log p * 1 * 1 := by gcongr
    _ = _ := by ring

private lemma arith_final (t N η L X U₀ CE lg : ℝ) (htpos : 0 < t) (hNpos : 0 < N) (hη : 0 < η)
    (hL2 : 2 ≤ L) (hLX : 2 * lg ≤ 3 * L) (hlg : 0 < lg) (hX0 : 0 < X) (hU₀ : 0 ≤ U₀)
    (hCE : 2 * CE ≤ η ^ 2 * N / 5000)
    (hmain : L * (t * (η * N)) ^ 2 ≤ N * (t * (2 * X + t * (2 * CE) + X * U₀))) :
    t ≤ 3 * (2 + U₀) * X / (η ^ 2 * N * lg) := by
  have hL0 : 0 < L := by linarith
  have hdiv : L * (t * η ^ 2 * N) ≤ 2 * X + t * (2 * CE) + X * U₀ := by
    have hpos : 0 < N * t := mul_pos hNpos htpos
    have : (N * t) * (L * (t * η ^ 2 * N)) ≤ (N * t) * (2 * X + t * (2 * CE) + X * U₀) := by
      have e1 : (N * t) * (L * (t * η ^ 2 * N)) = L * (t * (η * N)) ^ 2 := by ring
      have e2 : (N * t) * (2 * X + t * (2 * CE) + X * U₀) =
          N * (t * (2 * X + t * (2 * CE) + X * U₀)) := by ring
      rw [e1, e2]; exact hmain
    exact le_of_mul_le_mul_left this hpos
  have hZ : 0 ≤ t * η ^ 2 * N := by positivity
  have hmul : t * (2 * CE) ≤ (t * η ^ 2 * N) / 5000 := by
    calc t * (2 * CE) ≤ t * (η ^ 2 * N / 5000) := mul_le_mul_of_nonneg_left hCE htpos.le
      _ = _ := by ring
  have hfin : (t * η ^ 2 * N) * lg ≤ 3 * (2 + U₀) * X := by
    have a1 : (t * η ^ 2 * N) * (2 * lg) ≤ (t * η ^ 2 * N) * (3 * L) :=
      mul_le_mul_of_nonneg_left hLX hZ
    have a2 : (t * η ^ 2 * N) * (L - 2) ≥ 0 := mul_nonneg hZ (by linarith)
    nlinarith [a1, a2, hdiv, hmul]
  rw [le_div_iff₀ (by positivity)]
  nlinarith [hfin]

private lemma gram_sum_bound (C₁ U₀ : ℝ) (hC₁ : 1 ≤ C₁) (hL : L22 C₁)
    (hU : ∀ F : Finset ℝ, (∀ Δ ∈ F, 1 ≤ |Δ|) → (∀ Δ ∈ F, ∀ Δ' ∈ F, Δ ≠ Δ' → 1 ≤ |Δ - Δ'|) →
      ∑ Δ ∈ F, Mval Δ ≤ U₀)
    (X : ℝ) (hXe : Real.exp 4 ≤ X)
    (hG2 : ∑ p ∈ primesUpTo X, u0 ((p : ℝ) / X) * Real.log p ≤ 2 * X)
    (D T η : ℝ) (hD : X ≤ D) (hT : 0 ≤ T) (P : Finset ℕ) (E : ℝ) (hE0 : 0 < E)
    (hE : E = Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D * (1 + T)))
    (cells : Finset ((Σ f : ℕ, DirichletCharacter ℂ f) × ℝ))
    (h1 : ∀ c ∈ cells, IsPrimCond D c.1 ∧ c.2 ∈ exceptionalSet P T η c.1)
    (h2 : ∀ c ∈ cells, ∀ c' ∈ cells, c ≠ c' → c.1 = c'.1 → 1 ≤ |c.2 - c'.2|) :
    ∑ c ∈ cells, ∑ c' ∈ cells, ‖Gram X c c'‖ ≤
      (cells.card : ℝ) * (2 * X + (cells.card : ℝ) * (2 * (C₁ * E)) + X * U₀) := by
  have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos 4) hXe
  have hbound : ∀ c ∈ cells, ∀ c' ∈ cells, ‖Gram X c c'‖ ≤
      ((if c = c' then 2 * X else 0) + 2 * (C₁ * E) +
        (if (c ≠ c' ∧ c.1 = c'.1) then X * Mval (c.2 - c'.2) else 0)) := by
    intro c hc c' hc'
    have hCE : 0 ≤ 2 * (C₁ * E) := by positivity
    by_cases hcc : c = c'
    · subst hcc
      have hd := gram_diag X hG2 c
      have hcc2 : ¬ (c ≠ c ∧ c.1 = c.1) := by simp
      rw [if_pos rfl, if_neg hcc2]
      linarith
    · have hpb := pair_bound' C₁ (by linarith) hL X D T hXe hD hT c c' (h1 c hc).1 (h1 c' hc').1
        (h1 c hc).2.1 (h1 c' hc').2.1
      rw [← hE] at hpb
      rw [if_neg hcc]
      by_cases hs : c.1 = c'.1
      · rw [if_pos hs] at hpb
        rw [if_pos ⟨hcc, hs⟩]
        linarith
      · rw [if_neg hs] at hpb
        rw [if_neg (fun h => hs h.2)]
        linarith
  have hsepsum : ∀ c ∈ cells, ∑ c' ∈ cells,
      (if (c ≠ c' ∧ c.1 = c'.1) then X * Mval (c.2 - c'.2) else 0) ≤ X * U₀ := by
    intro c hc
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hX0.le
    have hinj : Set.InjOn (fun c' : (Σ f : ℕ, DirichletCharacter ℂ f) × ℝ => c.2 - c'.2)
        ↑(cells.filter (fun c' => c ≠ c' ∧ c.1 = c'.1)) := by
      intro a ha b hb hab
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      simp only at hab
      have h12 : a.2 = b.2 := by linarith
      exact Prod.ext (ha'.2.symm.trans hb'.2) h12
    rw [← Finset.sum_image hinj]
    apply hU
    · intro Δ hΔ
      obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hΔ
      have := Finset.mem_filter.mp hc'
      exact h2 c hc c' this.1 this.2.1 this.2.2
    · intro Δ hΔ Δ' hΔ' hne
      obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hΔ
      obtain ⟨c'', hc'', rfl⟩ := Finset.mem_image.mp hΔ'
      have h' := Finset.mem_filter.mp hc'
      have h'' := Finset.mem_filter.mp hc''
      have hne2 : c' ≠ c'' := fun h => hne (by rw [h])
      have := h2 c' h'.1 c'' h''.1 hne2 (h'.2.2.symm.trans h''.2.2)
      have e : c.2 - c'.2 - (c.2 - c''.2) = -(c'.2 - c''.2) := by ring
      rw [e, abs_neg]
      exact this
  calc ∑ c ∈ cells, ∑ c' ∈ cells, ‖Gram X c c'‖
      ≤ ∑ c ∈ cells, ∑ c' ∈ cells, ((if c = c' then 2 * X else 0) + 2 * (C₁ * E) +
        (if (c ≠ c' ∧ c.1 = c'.1) then X * Mval (c.2 - c'.2) else 0)) :=
        Finset.sum_le_sum (fun c hc => Finset.sum_le_sum (fun c' hc' => hbound c hc c' hc'))
    _ = ∑ c ∈ cells, ((∑ c' ∈ cells, (if c = c' then 2 * X else 0)) +
          ((cells.card : ℝ) * (2 * (C₁ * E))) +
          ∑ c' ∈ cells, (if (c ≠ c' ∧ c.1 = c'.1) then X * Mval (c.2 - c'.2) else 0)) := by
        apply Finset.sum_congr rfl
        intro c _
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ c ∈ cells, (2 * X + (cells.card : ℝ) * (2 * (C₁ * E)) + X * U₀) := by
        apply Finset.sum_le_sum
        intro c hc
        have := hsepsum c hc
        simp only [Finset.sum_ite_eq, if_pos hc]
        linarith
    _ = (cells.card : ℝ) * (2 * X + (cells.card : ℝ) * (2 * (C₁ * E)) + X * U₀) := by
        rw [Finset.sum_const, nsmul_eq_mul]

private theorem core (C₁ U₀ : ℝ) (hC₁ : 1 ≤ C₁) (hU₀ : 0 ≤ U₀) (hL : L22 C₁)
    (hU : ∀ F : Finset ℝ, (∀ Δ ∈ F, 1 ≤ |Δ|) → (∀ Δ ∈ F, ∀ Δ' ∈ F, Δ ≠ Δ' → 1 ≤ |Δ - Δ'|) →
      ∑ Δ ∈ F, Mval Δ ≤ U₀)
    (X : ℝ) (hX27 : 27 ≤ X) (hXe : Real.exp 4 ≤ X)
    (hG2 : ∑ p ∈ primesUpTo X, u0 ((p : ℝ) / X) * Real.log p ≤ 2 * X)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ X / 3 < p ∧ (p : ℝ) ≤ X)
    (D T η : ℝ) (hD : X ≤ D) (hT : 0 ≤ T) (hη : 0 < η)
    (hyp : 10 ^ 4 * C₁ * (Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D * (1 + T))) ≤
      η ^ 2 * P.card)
    (cells : Finset ((Σ f : ℕ, DirichletCharacter ℂ f) × ℝ))
    (h1 : ∀ c ∈ cells, IsPrimCond D c.1 ∧ c.2 ∈ exceptionalSet P T η c.1)
    (h2 : ∀ c ∈ cells, ∀ c' ∈ cells, c ≠ c' → c.1 = c'.1 → 1 ≤ |c.2 - c'.2|) :
    (cells.card : ℝ) ≤ 3 * (2 + U₀) * X / (η ^ 2 * P.card * Real.log X) := by
  have hX0 : 0 < X := by linarith
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D * (1 + T)) :=
    ⟨_, rfl⟩
  rw [← hE] at hyp
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (P.card : ℝ) := ⟨_, rfl⟩
  rw [← hN] at hyp ⊢
  have hlogX4 : 4 ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos 4) hXe
    rwa [Real.log_exp] at this
  have hlog27 : 3 * Real.log 3 ≤ Real.log X := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 27) hX27
    have e : Real.log 27 = 3 * Real.log 3 := by
      rw [show (27 : ℝ) = 3 ^ 3 by norm_num, Real.log_pow]; norm_num
    linarith
  have hlog3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = Real.log (X / 3) := ⟨_, rfl⟩
  have hLe : L = Real.log X - Real.log 3 := by
    rw [hLdef, Real.log_div hX0.ne' (by norm_num)]
  have hL2 : 2 ≤ L := by linarith
  have hLX : 2 * Real.log X ≤ 3 * L := by linarith
  have hD5 : 5 ≤ D := by
    have := Real.add_one_le_exp (4 : ℝ)
    linarith
  have hElogD : 0 < Real.log (3 * D * (1 + T)) := Real.log_pos (by nlinarith)
  have hE0 : 0 < E := by
    rw [hE]
    exact mul_pos (mul_pos (Real.sqrt_pos.mpr hX0) (pow_pos (by linarith) 2)) hElogD
  have hNpos : 0 < N := by
    have h1' : 0 < 10 ^ 4 * C₁ * E := by positivity
    have h2' : 0 < η ^ 2 * N := lt_of_lt_of_le h1' hyp
    by_contra hneg
    push_neg at hneg
    nlinarith [sq_nonneg η]
  have hC1E : 2 * (C₁ * E) ≤ η ^ 2 * N / 5000 := by linarith
  have hlgpos : 0 < Real.log X := by linarith
  rcases Finset.eq_empty_or_nonempty cells with hemp | hne
  · rw [hemp]
    simp only [Finset.card_empty, Nat.cast_zero]
    apply div_nonneg
    · positivity
    · positivity
  have htpos : (0 : ℝ) < (cells.card : ℝ) := by exact_mod_cast hne.card_pos
  -- the exceptional sums
  have hex : ∀ c ∈ cells, η * N ≤ ‖∑ p ∈ P, acell c p‖ := by
    intro c hc
    have := (h1 c hc).2.2
    rw [hN]
    exact this
  have hsum_ge : (cells.card : ℝ) * (η * N) ≤ ∑ c ∈ cells, ‖∑ p ∈ P, acell c p‖ := by
    calc (cells.card : ℝ) * (η * N) = ∑ _c ∈ cells, (η * N) := by simp
      _ ≤ _ := Finset.sum_le_sum hex
  -- Cauchy-Schwarz and Gram expansion
  have hPpr : P ⊆ primesUpTo X := by
    intro p hp
    obtain ⟨hpp, _, hpX⟩ := hP p hp
    unfold primesUpTo
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, hpp⟩
    have : (p : ℝ) ≤ (⌈2 * X⌉₊ : ℝ) := le_trans hpX (le_trans (by linarith) (Nat.le_ceil _))
    have : p ≤ ⌈2 * X⌉₊ := by exact_mod_cast this
    omega
  have hW0 : ∀ p ∈ primesUpTo X, 0 ≤ u0 ((p : ℝ) / X) * Real.log p :=
    fun p _ => mul_nonneg (u0_nonneg _) (Real.log_natCast_nonneg p)
  have hWL : ∀ p ∈ P, L ≤ u0 ((p : ℝ) / X) * Real.log p := by
    intro p hp
    obtain ⟨hpp, hp3, hpX⟩ := hP p hp
    have hu : u0 ((p : ℝ) / X) = 1 := by
      apply u0_eq_one
      · rw [le_div_iff₀ hX0]; linarith
      · rw [div_le_one hX0]; exact hpX
    rw [hu, one_mul, hLdef]
    exact Real.log_le_log (by positivity) hp3.le
  have hcs := cs_gram cells acell P (primesUpTo X) hPpr (fun p => u0 ((p : ℝ) / X) * Real.log p) L
    hW0 hWL (by linarith)
  have hcs' : L * (∑ c ∈ cells, ‖∑ p ∈ P, acell c p‖) ^ 2 ≤
      N * ∑ c ∈ cells, ∑ c' ∈ cells, ‖Gram X c c'‖ := by
    rw [hN]; exact hcs
  have hsumβ := gram_sum_bound C₁ U₀ hC₁ hL hU X hXe hG2 D T η hD hT P E hE0 hE cells h1 h2
  have hsq : ((cells.card : ℝ) * (η * N)) ^ 2 ≤ (∑ c ∈ cells, ‖∑ p ∈ P, acell c p‖) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsum_ge 2
  have hL0 : 0 < L := by linarith
  have hmain : L * ((cells.card : ℝ) * (η * N)) ^ 2 ≤
      N * ((cells.card : ℝ) * (2 * X + (cells.card : ℝ) * (2 * (C₁ * E)) + X * U₀)) := by
    calc L * ((cells.card : ℝ) * (η * N)) ^ 2
        ≤ L * (∑ c ∈ cells, ‖∑ p ∈ P, acell c p‖) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq hL0.le
      _ ≤ N * ∑ c ∈ cells, ∑ c' ∈ cells, ‖Gram X c c'‖ := hcs'
      _ ≤ _ := mul_le_mul_of_nonneg_left hsumβ hNpos.le
  exact arith_final (cells.card : ℝ) N η L X U₀ (C₁ * E) (Real.log X) htpos hNpos hη hL2 hLX hlgpos
    hX0 hU₀ hC1E hmain

end CarmichaelShort

namespace CarmichaelShort

open scoped Classical

/-- the statement of `grh_prime_sum_twisted` (Lemma 2.2) -/
private def GRHPrimeSumTwistedStatement : Prop :=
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

private lemma sep_max (E : Set ℝ) (B : ℕ)
    (hB : ∀ F : Finset ℝ, ↑F ⊆ E → (∀ Δ ∈ F, ∀ Δ' ∈ F, Δ ≠ Δ' → 1 ≤ |Δ - Δ'|) → F.card ≤ B) :
    ∃ F : Finset ℝ, ↑F ⊆ E ∧ (∀ Δ ∈ F, ∀ Δ' ∈ F, Δ ≠ Δ' → 1 ≤ |Δ - Δ'|) ∧
      ∀ x ∈ E, ∃ ω ∈ F, |x - ω| ≤ 1 := by
  let Sset : Set ℕ := {n | ∃ F : Finset ℝ, ↑F ⊆ E ∧
    (∀ Δ ∈ F, ∀ Δ' ∈ F, Δ ≠ Δ' → 1 ≤ |Δ - Δ'|) ∧ F.card = n}
  have hne : Sset.Nonempty := ⟨0, ∅, by simp, by simp, by simp⟩
  have hbdd : BddAbove Sset := ⟨B, by rintro n ⟨F, hF, hs, rfl⟩; exact hB F hF hs⟩
  obtain ⟨F, hF, hs, hcard⟩ := Nat.sSup_mem hne hbdd
  refine ⟨F, hF, hs, ?_⟩
  intro x hx
  by_contra hcon
  push_neg at hcon
  have hxF : x ∉ F := fun h => by have := hcon x h; rw [sub_self, abs_zero] at this; linarith
  have hmem : (insert x F).card ∈ Sset := by
    refine ⟨insert x F, ?_, ?_, rfl⟩
    · rw [Finset.coe_insert, Set.insert_subset_iff]
      exact ⟨hx, hF⟩
    · intro Δ hΔ Δ' hΔ' hne'
      rw [Finset.mem_insert] at hΔ hΔ'
      rcases hΔ with rfl | hΔ <;> rcases hΔ' with rfl | hΔ'
      · exact absurd rfl hne'
      · exact (hcon Δ' hΔ').le
      · rw [abs_sub_comm]; exact (hcon Δ hΔ).le
      · exact hs Δ hΔ Δ' hΔ' hne'
  have := le_csSup hbdd hmem
  rw [Finset.card_insert_of_notMem hxF, hcard] at this
  omega

private theorem few_exceptional_cells_of (hL : GRHPrimeSumTwistedStatement)
    (hGRH : ABCarmichael.GRHStatement) :
    ∃ C₁ U₀ X₀ : ℝ, 1 ≤ C₁ ∧ 0 ≤ U₀ ∧ ∀ X : ℝ, X₀ ≤ X →
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ X / 3 < p ∧ (p : ℝ) ≤ X) →
    ∀ D T η : ℝ, X ≤ D → 0 ≤ T → 0 < η → η ≤ 1 / 3 →
    10 ^ 4 * C₁ * (Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D * (1 + T))) ≤ η ^ 2 * P.card →
    -- K = C₂ X / (η² N log X) with C₂ = 3 (2 + U₀)
    (∀ cells : Finset ((Σ f : ℕ, DirichletCharacter ℂ f) × ℝ),
        (∀ c ∈ cells, IsPrimCond D c.1 ∧ c.2 ∈ exceptionalSet P T η c.1) →
        (∀ c ∈ cells, ∀ c' ∈ cells, c ≠ c' → c.1 = c'.1 → 1 ≤ |c.2 - c'.2|) →
        (cells.card : ℝ) ≤ 3 * (2 + U₀) * X / (η ^ 2 * P.card * Real.log X)) ∧
    (∀ S : Finset (Σ f : ℕ, DirichletCharacter ℂ f),
        (∀ χ ∈ S, IsPrimCond D χ ∧ (exceptionalSet P T η χ).Nonempty) →
        (S.card : ℝ) ≤ 3 * (2 + U₀) * X / (η ^ 2 * P.card * Real.log X)) ∧
    (∀ S : Finset (Σ f : ℕ, DirichletCharacter ℂ f), (∀ χ ∈ S, IsPrimCond D χ) →
        ∑ χ ∈ S, (MeasureTheory.volume (exceptionalSet P T η χ)).toReal ≤
          2 * (3 * (2 + U₀) * X / (η ^ 2 * P.card * Real.log X))) := by
  obtain ⟨C, hC⟩ := hL hGRH u0 u0_smooth u0_compact u0_tsupport_pos
  have hC' : L22 C := hC
  have hL1 : L22 (max C 1) := L22_mono C _ (le_max_left _ _) hC'
  obtain ⟨A, hA0, hA⟩ := mellin_decay u0 u0_smooth (1 / 4) 2 (by norm_num) (by norm_num)
    u0_tsupport_Ioo
  obtain ⟨U₀, hU₀, hU⟩ := sep_sum A hA0 Mval (fun Δ => norm_nonneg _) hA
  obtain ⟨X₁, hX₁, hG⟩ := G2 (max C 1) hL1
  refine ⟨max C 1, U₀, max X₁ 27, le_max_right _ _, hU₀, ?_⟩
  intro X hX P hP D T η hD hT hη hη3 hyp
  have hX1 : X₁ ≤ X := le_trans (le_max_left _ _) hX
  have hX27 : 27 ≤ X := le_trans (le_max_right _ _) hX
  have hXe : Real.exp 4 ≤ X := le_trans hX₁ hX1
  have hcore : ∀ cells : Finset ((Σ f : ℕ, DirichletCharacter ℂ f) × ℝ),
      (∀ c ∈ cells, IsPrimCond D c.1 ∧ c.2 ∈ exceptionalSet P T η c.1) →
      (∀ c ∈ cells, ∀ c' ∈ cells, c ≠ c' → c.1 = c'.1 → 1 ≤ |c.2 - c'.2|) →
      (cells.card : ℝ) ≤ 3 * (2 + U₀) * X / (η ^ 2 * P.card * Real.log X) := fun cells h1 h2 =>
    core (max C 1) U₀ (le_max_right _ _) hU₀ hL1 hU X hX27 hXe (hG X hX1) P hP D T η hD hT hη hyp
      cells h1 h2
  refine ⟨hcore, ?_, ?_⟩
  · intro S hS
    let w : (Σ f : ℕ, DirichletCharacter ℂ f) → ℝ := fun χ =>
      if h : (exceptionalSet P T η χ).Nonempty then h.some else 0
    have hw : ∀ χ ∈ S, w χ ∈ exceptionalSet P T η χ := by
      intro χ hχ
      have h := (hS χ hχ).2
      simp only [w, dif_pos h]
      exact h.some_mem
    have hcard : (S.image (fun χ => (χ, w χ))).card = S.card :=
      Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)
    rw [← hcard]
    apply hcore
    · intro c hc
      obtain ⟨χ, hχ, rfl⟩ := Finset.mem_image.mp hc
      exact ⟨(hS χ hχ).1, hw χ hχ⟩
    · intro c hc c' hc' hne h1
      obtain ⟨χ, hχ, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨χ', hχ', rfl⟩ := Finset.mem_image.mp hc'
      exfalso
      apply hne
      simp only at h1
      rw [h1]
  · intro S hS
    have hmax : ∀ χ ∈ S, ∃ F : Finset ℝ, ↑F ⊆ exceptionalSet P T η χ ∧
        (∀ Δ ∈ F, ∀ Δ' ∈ F, Δ ≠ Δ' → 1 ≤ |Δ - Δ'|) ∧
        ∀ x ∈ exceptionalSet P T η χ, ∃ ω ∈ F, |x - ω| ≤ 1 := by
      intro χ hχ
      apply sep_max _ ⌊3 * (2 + U₀) * X / (η ^ 2 * P.card * Real.log X)⌋₊
      intro F hF hsep
      apply Nat.le_floor
      have := hcore (F.image (fun ω => (χ, ω))) ?_ ?_
      · have hinj : Function.Injective (fun ω : ℝ => (χ, ω)) := fun a b h => (Prod.mk.inj h).2
        rw [Finset.card_image_of_injective F hinj] at this
        exact_mod_cast this
      · intro c hc
        obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hc
        exact ⟨(hS χ hχ), hF hω⟩
      · intro c hc c' hc' hne _
        obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hc
        obtain ⟨ω', hω', rfl⟩ := Finset.mem_image.mp hc'
        have : ω ≠ ω' := fun h => hne (by rw [h])
        exact hsep ω hω ω' hω' this
    choose! F hF using hmax
    have hvol : ∀ χ ∈ S, (MeasureTheory.volume (exceptionalSet P T η χ)).toReal ≤
        2 * ((F χ).card : ℝ) := by
      intro χ hχ
      obtain ⟨hsub, hsep, hcov⟩ := hF χ hχ
      have h1 : exceptionalSet P T η χ ⊆ ⋃ ω ∈ F χ, Set.Icc (ω - 1) (ω + 1) := by
        intro x hx
        obtain ⟨ω, hω, hle⟩ := hcov x hx
        simp only [Set.mem_iUnion]
        rw [abs_le] at hle
        exact ⟨ω, hω, by constructor <;> linarith [hle.1, hle.2]⟩
      have h2 : MeasureTheory.volume (exceptionalSet P T η χ) ≤
          ENNReal.ofReal (2 * ((F χ).card : ℝ)) := by
        calc MeasureTheory.volume (exceptionalSet P T η χ)
            ≤ MeasureTheory.volume (⋃ ω ∈ F χ, Set.Icc (ω - 1) (ω + 1)) :=
              MeasureTheory.measure_mono h1
          _ ≤ ∑ ω ∈ F χ, MeasureTheory.volume (Set.Icc (ω - 1) (ω + 1)) :=
              MeasureTheory.measure_biUnion_finset_le _ _
          _ = ∑ ω ∈ F χ, ENNReal.ofReal 2 :=
              Finset.sum_congr rfl (fun ω _ => by rw [Real.volume_Icc]; congr 1; ring)
          _ = ENNReal.ofReal (2 * ((F χ).card : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
                ← ENNReal.ofReal_mul (by positivity)]
              congr 1; ring
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) h2
    have hcells : ((S.biUnion (fun χ => (F χ).image (fun ω => (χ, ω)))).card : ℝ) =
        ∑ χ ∈ S, ((F χ).card : ℝ) := by
      rw [Finset.card_biUnion]
      · push_cast
        apply Finset.sum_congr rfl
        intro χ _
        have hinj : Function.Injective (fun ω : ℝ => (χ, ω)) := fun a b h => (Prod.mk.inj h).2
        rw [Finset.card_image_of_injective (F χ) hinj]
      · intro x _ y _ hxy
        refine Finset.disjoint_left.mpr ?_
        intro z hz hz'
        obtain ⟨ω, _, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨ω', _, h⟩ := Finset.mem_image.mp hz'
        exact hxy (Prod.mk.inj h).1.symm
    have hK := hcore (S.biUnion (fun χ => (F χ).image (fun ω => (χ, ω)))) ?_ ?_
    · calc ∑ χ ∈ S, (MeasureTheory.volume (exceptionalSet P T η χ)).toReal
          ≤ ∑ χ ∈ S, 2 * ((F χ).card : ℝ) := Finset.sum_le_sum hvol
        _ = 2 * ((S.biUnion (fun χ => (F χ).image (fun ω => (χ, ω)))).card : ℝ) := by
            rw [hcells, Finset.mul_sum]
        _ ≤ _ := by linarith
    · intro c hc
      obtain ⟨χ, hχ, hc2⟩ := Finset.mem_biUnion.mp hc
      obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hc2
      exact ⟨hS χ hχ, (hF χ hχ).1 hω⟩
    · intro c hc c' hc' hne h1
      obtain ⟨χ, hχ, hc2⟩ := Finset.mem_biUnion.mp hc
      obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hc2
      obtain ⟨χ', hχ', hc2'⟩ := Finset.mem_biUnion.mp hc'
      obtain ⟨ω', hω', rfl⟩ := Finset.mem_image.mp hc2'
      simp only at h1
      subst h1
      have : ω ≠ ω' := fun h => hne (by rw [h])
      exact (hF χ hχ).2.1 ω hω ω' hω' this

end CarmichaelShort

private theorem solution_local (hL : CarmichaelShort.GRHPrimeSumTwistedStatement)
    (hGRH : ABCarmichael.GRHStatement) :
    ∃ C₁ U₀ X₀ : ℝ, 1 ≤ C₁ ∧ 0 ≤ U₀ ∧ ∀ X : ℝ, X₀ ≤ X →
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ X / 3 < p ∧ (p : ℝ) ≤ X) →
    ∀ D T η : ℝ, X ≤ D → 0 ≤ T → 0 < η → η ≤ 1 / 3 →
    10 ^ 4 * C₁ * (Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D * (1 + T))) ≤ η ^ 2 * P.card →
    -- K = C₂ X / (η² N log X) with C₂ = 3 (2 + U₀)
    (∀ cells : Finset ((Σ f : ℕ, DirichletCharacter ℂ f) × ℝ),
        (∀ c ∈ cells, IsPrimCond D c.1 ∧ c.2 ∈ exceptionalSet P T η c.1) →
        (∀ c ∈ cells, ∀ c' ∈ cells, c ≠ c' → c.1 = c'.1 → 1 ≤ |c.2 - c'.2|) →
        (cells.card : ℝ) ≤ 3 * (2 + U₀) * X / (η ^ 2 * P.card * Real.log X)) ∧
    (∀ S : Finset (Σ f : ℕ, DirichletCharacter ℂ f),
        (∀ χ ∈ S, IsPrimCond D χ ∧ (exceptionalSet P T η χ).Nonempty) →
        (S.card : ℝ) ≤ 3 * (2 + U₀) * X / (η ^ 2 * P.card * Real.log X)) ∧
    (∀ S : Finset (Σ f : ℕ, DirichletCharacter ℂ f), (∀ χ ∈ S, IsPrimCond D χ) →
        ∑ χ ∈ S, (MeasureTheory.volume (exceptionalSet P T η χ)).toReal ≤
          2 * (3 * (2 + U₀) * X / (η ^ 2 * P.card * Real.log X))) :=
  CarmichaelShort.few_exceptional_cells_of hL hGRH


theorem _root_.P2MRelease.sol_CarmichaelShort_few_exceptional_cells (hGRH : ABCarmichael.GRHStatement) :
    ∃ C₁ U₀ X₀ : ℝ, 1 ≤ C₁ ∧ 0 ≤ U₀ ∧ ∀ X : ℝ, X₀ ≤ X →
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ X / 3 < p ∧ (p : ℝ) ≤ X) →
    ∀ D T η : ℝ, X ≤ D → 0 ≤ T → 0 < η → η ≤ 1 / 3 →
    10 ^ 4 * C₁ * (Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D * (1 + T))) ≤ η ^ 2 * P.card →
    -- K = C₂ X / (η² N log X) with C₂ = 3 (2 + U₀)
    (∀ cells : Finset ((Σ f : ℕ, DirichletCharacter ℂ f) × ℝ),
        (∀ c ∈ cells, IsPrimCond D c.1 ∧ c.2 ∈ exceptionalSet P T η c.1) →
        (∀ c ∈ cells, ∀ c' ∈ cells, c ≠ c' → c.1 = c'.1 → 1 ≤ |c.2 - c'.2|) →
        (cells.card : ℝ) ≤ 3 * (2 + U₀) * X / (η ^ 2 * P.card * Real.log X)) ∧
    (∀ S : Finset (Σ f : ℕ, DirichletCharacter ℂ f),
        (∀ χ ∈ S, IsPrimCond D χ ∧ (exceptionalSet P T η χ).Nonempty) →
        (S.card : ℝ) ≤ 3 * (2 + U₀) * X / (η ^ 2 * P.card * Real.log X)) ∧
    (∀ S : Finset (Σ f : ℕ, DirichletCharacter ℂ f), (∀ χ ∈ S, IsPrimCond D χ) →
        ∑ χ ∈ S, (MeasureTheory.volume (exceptionalSet P T η χ)).toReal ≤
          2 * (3 * (2 + U₀) * X / (η ^ 2 * P.card * Real.log X))) := by
  exact CarmichaelShort.few_exceptional_cells_of
    (by intro h u hu hs hp; exact CarmichaelShort.grh_prime_sum_twisted h u hu hs hp) hGRH
