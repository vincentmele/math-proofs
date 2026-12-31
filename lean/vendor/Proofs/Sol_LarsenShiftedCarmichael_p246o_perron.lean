/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246o_perron`, Prove2Me theorem 87c1e4c1-d63d-5051-b6fb-9d5776fdfe89
  https://prove2.me/theorems/87c1e4c1-d63d-5051-b6fb-9d5776fdfe89
Submission 06dfcb6f-d751-461e-94dc-ab51e7768318 by vincentmele,
  submitted 2026-12-30 04:47 UTC, accepted 2026-12-30 04:48 UTC.
Statement by vincentmele, published 2026-12-30 04:44 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 04:48 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246o_perron`;
  9 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib

/-!
# Perron's formula for the Riesz mean of the Möbius function

For `x > 0` and `κ > 1`,
`∑_{n ≤ x} μ(n) (x - n) = (x / 2π) ∫ x^s / (s (s+1) ζ(s)) dt`, `s = κ + i t`.
The kernel `u ↦ max (1 - u) 0` has Mellin transform `1/s - 1/(s+1) = 1/(s(s+1))`; Mellin inversion
(Mathlib's `mellinInv_mellin_eq`) at `u = n/x`, the Dirichlet series `1/ζ(s) = ∑ μ(n) n^{-s}`, and the
interchange of sum and integral (absolute convergence) give the formula.
-/

open Complex MeasureTheory Set

namespace P246oPerron

/-- The Riesz kernel `u ↦ (1 - u)⁺`. -/
private noncomputable def kern (u : ℝ) : ℂ := ((max (1 - u) 0 : ℝ) : ℂ)

private lemma kern_continuous : Continuous kern := by
  unfold kern; fun_prop

private lemma kern_eqOn : EqOn kern (fun t => indicator (Ioc 0 1) (fun _ => (1 : ℂ)) t -
    indicator (Ioc 0 1) (fun t : ℝ => (t : ℂ) ^ (1 : ℂ)) t) (Ioi 0) := by
  intro u hu
  simp only [kern]
  by_cases h : u ≤ 1
  · have hm : u ∈ Ioc (0 : ℝ) 1 := ⟨hu, h⟩
    rw [indicator_of_mem hm, indicator_of_mem hm, cpow_one, max_eq_left (by linarith)]
    push_cast; ring
  · have hm : u ∉ Ioc (0 : ℝ) 1 := fun h' => h h'.2
    rw [indicator_of_notMem hm, indicator_of_notMem hm, max_eq_right (by linarith)]
    simp

private lemma kern_hasMellin {s : ℂ} (hs : 0 < s.re) : HasMellin kern s (1 / s - 1 / (s + 1)) := by
  have h1 := hasMellin_one_Ioc hs
  have h2 := hasMellin_cpow_Ioc (1 : ℂ) (s := s) (by simp; linarith)
  have h3 := hasMellin_sub h1.1 h2.1
  rw [h1.2, h2.2] at h3
  refine ⟨?_, ?_⟩
  · have h31 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) •
        ((Ioc 0 1).indicator (fun _ => (1 : ℂ)) t -
          (Ioc 0 1).indicator (fun t : ℝ => (t : ℂ) ^ (1 : ℂ)) t)) (Ioi 0) := h3.1
    unfold MellinConvergent
    refine h31.congr_fun ?_ measurableSet_Ioi
    intro u hu
    simp only [kern_eqOn hu]
  · rw [← h3.2]
    unfold mellin
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro u hu
    simp only [kern_eqOn hu]

private lemma norm_ss1_inv_le {κ : ℝ} (hκ : 1 ≤ κ) (t : ℝ) :
    ‖1 / (((κ : ℂ) + t * I) * ((κ : ℂ) + t * I + 1))‖ ≤ (1 + t ^ 2)⁻¹ := by
  have e1 : ‖(κ : ℂ) + t * I‖ = √(κ ^ 2 + t ^ 2) := norm_add_mul_I κ t
  have e2 : ‖(κ : ℂ) + t * I + 1‖ = √((κ + 1) ^ 2 + t ^ 2) := by
    have : (κ : ℂ) + t * I + 1 = ((κ + 1 : ℝ) : ℂ) + t * I := by push_cast; ring
    rw [this, norm_add_mul_I]
  have h1 : √(1 + t ^ 2) ≤ √(κ ^ 2 + t ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have h2 : √(1 + t ^ 2) ≤ √((κ + 1) ^ 2 + t ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have h0 : 0 < √(1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsq : √(1 + t ^ 2) * √(1 + t ^ 2) = 1 + t ^ 2 := Real.mul_self_sqrt (by positivity)
  rw [norm_div, norm_one, norm_mul, e1, e2, one_div]
  apply inv_anti₀ (by positivity)
  rw [← hsq]
  exact mul_le_mul h1 h2 h0.le (le_trans h0.le h1)

private lemma integrable_ss1 {κ : ℝ} (hκ : 1 ≤ κ) :
    Integrable (fun t : ℝ => 1 / (((κ : ℂ) + t * I) * ((κ : ℂ) + t * I + 1))) := by
  refine integrable_inv_one_add_sq.mono' ?_ (Filter.Eventually.of_forall (norm_ss1_inv_le hκ))
  refine Continuous.aestronglyMeasurable ?_
  refine continuous_const.div (by fun_prop) ?_
  intro t h
  have hκ0 : ((κ : ℂ) + t * I) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  have hκ1 : ((κ : ℂ) + t * I + 1) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  exact mul_ne_zero hκ0 hκ1 h

/-- Mellin inversion for the kernel. -/
private lemma kern_inv {κ : ℝ} (hκ : 1 ≤ κ) {y : ℝ} (hy : 0 < y) :
    ∫ t : ℝ, (y : ℂ) ^ (-((κ : ℂ) + t * I)) * (1 / (((κ : ℂ) + t * I) * ((κ : ℂ) + t * I + 1))) =
      (2 * Real.pi : ℝ) * kern y := by
  have hre : ∀ t : ℝ, 0 < ((κ : ℂ) + t * I).re := fun t => by simp; linarith
  have hM : ∀ t : ℝ, mellin kern ((κ : ℂ) + t * I) =
      1 / (((κ : ℂ) + t * I) * ((κ : ℂ) + t * I + 1)) := by
    intro t
    rw [(kern_hasMellin (hre t)).2]
    have hκ0 : ((κ : ℂ) + t * I) ≠ 0 := fun h0 => by
      have := hre t; rw [h0] at this; simp at this
    have hκ1 : ((κ : ℂ) + t * I + 1) ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this; linarith
    field_simp
    ring
  have hconv : MellinConvergent kern (κ : ℂ) := (kern_hasMellin (by simp; linarith)).1
  have hvert : VerticalIntegrable (mellin kern) κ := by
    unfold VerticalIntegrable
    simp only [hM]
    exact integrable_ss1 hκ
  have := mellinInv_mellin_eq κ kern hy hconv hvert kern_continuous.continuousAt
  unfold mellinInv at this
  simp only [hM, smul_eq_mul] at this
  have h2π : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [← this, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_one_div_cancel h2π,
    Complex.ofReal_one, one_mul]

/-- `‖term μ s n‖ ≤ 1 / n^{Re s}`. -/
private lemma norm_term_mu_le (s : ℂ) (n : ℕ) :
    ‖LSeries.term (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s n‖ ≤ 1 / (n : ℝ) ^ s.re := by
  rw [LSeries.norm_term_eq]
  split_ifs with h
  · positivity
  · have hn : (0 : ℝ) < (n : ℝ) ^ s.re := Real.rpow_pos_of_pos (by positivity) _
    gcongr
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one

private lemma inv_zeta_eq {s : ℂ} (hs : 1 < s.re) :
    (riemannZeta s)⁻¹ = LSeries (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s := by
  have := LSeries_one_mul_Lseries_moebius hs
  rw [LSeries_one_eq_riemannZeta hs] at this
  exact (eq_inv_of_mul_eq_one_right this).symm

end P246oPerron

open P246oPerron in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246o_perron (x κ : ℝ) (hx : 0 < x) (hκ : 1 < κ) :
    ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * (x - n) : ℝ) : ℂ) =
      ((x / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, (x : ℂ) ^ ((κ : ℂ) + t * Complex.I) /
          (((κ : ℂ) + t * Complex.I) * ((κ : ℂ) + t * Complex.I + 1) *
            riemannZeta ((κ : ℂ) + t * Complex.I)) := by
  set μ' : ℕ → ℂ := fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ) with hμ'
  set S : ℝ → ℂ := fun t => (κ : ℂ) + t * I with hS
  have hSre : ∀ t, (S t).re = κ := fun t => by simp [hS]
  set W : ℝ → ℂ := fun t => 1 / (S t * (S t + 1)) with hW
  set F : ℕ → ℝ → ℂ := fun n t => LSeries.term μ' (S t) n * ((x : ℂ) ^ (S t) * W t) with hF
  -- the integrand is `∑' n, F n t`
  have hint : ∀ t : ℝ, (x : ℂ) ^ ((κ : ℂ) + t * I) /
      (((κ : ℂ) + t * I) * ((κ : ℂ) + t * I + 1) * riemannZeta ((κ : ℂ) + t * I)) = ∑' n, F n t := by
    intro t
    simp only [hF]
    rw [tsum_mul_right]
    have : ∑' n, LSeries.term μ' (S t) n = (riemannZeta (S t))⁻¹ := by
      rw [inv_zeta_eq (by rw [hSre]; exact hκ)]; rfl
    rw [this]
    simp only [hS, hW]
    rw [div_eq_mul_inv, mul_inv, one_div]
    ring
  have hxκ : ∀ t, ‖(x : ℂ) ^ (S t)‖ = x ^ κ := fun t => by
    rw [norm_cpow_eq_rpow_re_of_pos hx, hSre]
  -- domination
  have hFle : ∀ n t, ‖F n t‖ ≤ (1 / (n : ℝ) ^ κ * x ^ κ) * (1 + t ^ 2)⁻¹ := by
    intro n t
    simp only [hF, norm_mul, hxκ]
    have h1 := norm_term_mu_le (S t) n
    rw [hSre] at h1
    have h2 := norm_ss1_inv_le hκ.le t
    have h3 : 0 ≤ x ^ κ := by positivity
    calc ‖LSeries.term μ' (S t) n‖ * (x ^ κ * ‖W t‖)
        ≤ (1 / (n : ℝ) ^ κ) * (x ^ κ * (1 + t ^ 2)⁻¹) := by
          apply mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 h3) (by positivity) (by positivity)
      _ = (1 / (n : ℝ) ^ κ * x ^ κ) * (1 + t ^ 2)⁻¹ := by ring
  have hFcont : ∀ n, Continuous (F n) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [hF, LSeries.term_zero, zero_mul]; exact continuous_const
    · have hS0 : ∀ t, S t ≠ 0 := fun t h0 => by
        have := hSre t; rw [h0] at this; simp at this; linarith
      have hS1 : ∀ t, S t + 1 ≠ 0 := fun t h0 => by
        have := congrArg Complex.re h0; simp [hS] at this; linarith
      have hSc : Continuous S := by simp only [hS]; fun_prop
      have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
      simp only [hF, LSeries.term_of_ne_zero hn.ne', hW]
      refine Continuous.mul ?_ (Continuous.mul (hSc.const_cpow (Or.inl hx')) ?_)
      · refine continuous_const.div (hSc.const_cpow (Or.inl hn')) ?_
        intro t; exact Complex.cpow_ne_zero_iff.mpr (Or.inl hn')
      · exact continuous_const.div (hSc.mul (hSc.add continuous_const))
          (fun t => mul_ne_zero (hS0 t) (hS1 t))
  have hFint : ∀ n, Integrable (F n) := fun n =>
    (integrable_inv_one_add_sq.const_mul (1 / (n : ℝ) ^ κ * x ^ κ)).mono'
      (hFcont n).aestronglyMeasurable (Filter.Eventually.of_forall (hFle n))
  have hFsum : Summable fun n => ∫ t, ‖F n t‖ := by
    have hs : Summable fun n : ℕ => 1 / (n : ℝ) ^ κ * x ^ κ * Real.pi :=
      ((Real.summable_one_div_nat_rpow.mpr hκ).mul_right (x ^ κ)).mul_right Real.pi
    refine hs.of_nonneg_of_le (fun n => integral_nonneg fun t => norm_nonneg _) ?_
    intro n
    calc ∫ t, ‖F n t‖ ≤ ∫ t, (1 / (n : ℝ) ^ κ * x ^ κ) * (1 + t ^ 2)⁻¹ :=
          integral_mono (hFint n).norm (integrable_inv_one_add_sq.const_mul _) (hFle n)
      _ = 1 / (n : ℝ) ^ κ * x ^ κ * Real.pi := by
          rw [integral_const_mul, integral_univ_inv_one_add_sq]
  -- each integral
  have hFn : ∀ n : ℕ, ∫ t, F n t =
      if n = 0 then 0 else μ' n * ((2 * Real.pi : ℝ) * kern ((n : ℝ) / x)) := by
    intro n
    split_ifs with hn
    · subst hn; simp [hF]
    · have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hy : 0 < (n : ℝ) / x := div_pos hnpos hx
      have hpt : ∀ t, F n t = μ' n * ((((n : ℝ) / x : ℝ) : ℂ) ^ (-((κ : ℂ) + t * I)) *
          (1 / (((κ : ℂ) + t * I) * ((κ : ℂ) + t * I + 1)))) := by
        intro t
        simp only [hF, LSeries.term_of_ne_zero hn, hW, hS]
        have hc : ((((n : ℝ) / x : ℝ) : ℂ)) ^ (-((κ : ℂ) + t * I)) =
            (x : ℂ) ^ ((κ : ℂ) + t * I) / (n : ℂ) ^ ((κ : ℂ) + t * I) := by
          rw [div_eq_mul_inv, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hnpos.le
            (inv_nonneg.mpr hx.le), Complex.ofReal_inv, Complex.inv_cpow _ _ (by
              rw [Complex.arg_ofReal_of_nonneg hx.le]; exact Real.pi_pos.ne),
            Complex.cpow_neg, Complex.cpow_neg, inv_inv, Complex.ofReal_natCast]
          ring
        rw [hc]
        ring
      simp only [hpt]
      rw [integral_const_mul, kern_inv hκ.le hy]
  rw [show (∫ t : ℝ, (x : ℂ) ^ ((κ : ℂ) + t * I) /
      (((κ : ℂ) + t * I) * ((κ : ℂ) + t * I + 1) * riemannZeta ((κ : ℂ) + t * I))) =
      ∫ t, ∑' n, F n t from integral_congr_ae (Filter.Eventually.of_forall hint)]
  rw [← integral_tsum_of_summable_integral_norm hFint hFsum]
  simp only [hFn]
  -- reduce the series to a finite sum
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊x⌋₊)]
  · push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnx : (n : ℝ) ≤ x := by
      have := (Finset.mem_Icc.mp hn).2
      exact le_trans (by exact_mod_cast this) (Nat.floor_le hx.le)
    rw [if_neg (by omega)]
    have hk : kern ((n : ℝ) / x) = ((1 - (n : ℝ) / x : ℝ) : ℂ) := by
      simp only [kern]
      rw [max_eq_left]
      rw [sub_nonneg, div_le_one hx]; exact hnx
    rw [hk]
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    simp only [hμ']
    push_cast
    field_simp
  · intro n hn
    by_cases h0 : n = 0
    · simp [h0]
    · rw [if_neg h0]
      have hgt : x < (n : ℝ) := by
        have : ⌊x⌋₊ < n := by
          simp only [Finset.mem_Icc, not_and_or, not_le] at hn
          omega
        exact Nat.lt_of_floor_lt this
      have hk : kern ((n : ℝ) / x) = 0 := by
        simp only [kern]
        rw [max_eq_right]
        · simp
        · rw [sub_nonpos, le_div_iff₀ hx]; linarith
      rw [hk]; simp
