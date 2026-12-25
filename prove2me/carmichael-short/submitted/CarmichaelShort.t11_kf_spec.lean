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
open Filter

theorem bas_polylog (a c s : ℝ) (hs : 0 < s) :
    ∀ᶠ ℓ : ℝ in atTop, c * (Real.log ℓ) ^ a ≤ ℓ ^ s := by
  have h := (isLittleO_log_rpow_rpow_atTop a hs).bound (c := 1 / (|c| + 1)) (by positivity)
  filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with ℓ hℓ h1
  have hl : 0 ≤ Real.log ℓ := Real.log_nonneg h1.le
  have hℓ0 : 0 ≤ ℓ := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hl _), Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hℓ0 _)] at hℓ
  have hp : 0 ≤ Real.log ℓ ^ a := Real.rpow_nonneg hl _
  have hc1 : 0 < |c| + 1 := by positivity
  calc c * Real.log ℓ ^ a ≤ |c| * Real.log ℓ ^ a := mul_le_mul_of_nonneg_right (le_abs_self c) hp
    _ ≤ (|c| + 1) * Real.log ℓ ^ a := by nlinarith
    _ ≤ (|c| + 1) * (1 / (|c| + 1) * ℓ ^ s) := mul_le_mul_of_nonneg_left hℓ hc1.le
    _ = ℓ ^ s := by field_simp

theorem bas_loglog (c : ℝ) (hc : 0 < c) :
    ∀ᶠ ℓ : ℝ in atTop, c * Real.log (Real.log ℓ) ≤ Real.log ℓ := by
  have h0 := Real.isLittleO_log_id_atTop.comp_tendsto Real.tendsto_log_atTop
  have h := h0.bound (c := 1 / c) (by positivity)
  filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with ℓ hℓ h1
  have hl : 0 ≤ Real.log ℓ := Real.log_nonneg h1.le
  simp only [Function.comp, id, Real.norm_eq_abs] at hℓ
  rw [abs_of_nonneg hl] at hℓ
  have h2 : Real.log (Real.log ℓ) ≤ |Real.log (Real.log ℓ)| := le_abs_self _
  have h3 : c * Real.log (Real.log ℓ) ≤ c * (1 / c * Real.log ℓ) :=
    mul_le_mul_of_nonneg_left (h2.trans hℓ) hc.le
  have : c * (1 / c * Real.log ℓ) = Real.log ℓ := by field_simp
  linarith

theorem bas_Lam_eq (p : Par) (ℓ : ℝ) (hℓ : 1 < ℓ) :
    Lam p ℓ = 2 * Real.log ℓ + (2 * p.A0 + 10) * Real.log (Real.log ℓ) := by
  have hu : 0 < Real.log ℓ := Real.log_pos hℓ
  have hℓ0 : 0 < ℓ := by linarith
  unfold Lam Xf
  rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hu _).ne', Real.log_pow,
    Real.log_rpow hu]
  push_cast; ring

theorem bas_Xf_ge (p : Par) (hA0 : 1 ≤ p.A0) (ℓ : ℝ) (hℓ : 1 < ℓ) (hu : 1 ≤ Real.log ℓ) :
    ℓ ^ 2 ≤ Xf p ℓ := by
  unfold Xf
  have : (1 : ℝ) ≤ Real.log ℓ ^ (2 * p.A0 + 10) := Real.one_le_rpow hu (by linarith)
  nlinarith [sq_nonneg ℓ]

theorem bas_TA (p : Par) (hε0 : 0 < p.ε0) (hε1 : p.ε0 ≤ 1 / 10) (hA0 : 1 ≤ p.A0) :
    ∀ᶠ ℓ : ℝ in atTop, 1 < ℓ ∧ 3 ≤ Real.log ℓ ∧ 2 * Real.log ℓ ≤ Lam p ℓ ∧
      Lam p ℓ ≤ (2 + p.ε0) * Real.log ℓ := by
  have hB : 0 < (2 * p.A0 + 10) / p.ε0 := by positivity
  filter_upwards [bas_loglog _ hB, eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (3 : ℝ)] with ℓ h1 h2 h3
  have hu : 0 ≤ Real.log (Real.log ℓ) := Real.log_nonneg (by linarith)
  have e := bas_Lam_eq p ℓ h2
  refine ⟨h2, h3, ?_, ?_⟩
  · rw [e]; nlinarith
  · rw [e]
    have : (2 * p.A0 + 10) * Real.log (Real.log ℓ) ≤ p.ε0 * Real.log ℓ := by
      have h4 : (2 * p.A0 + 10) * Real.log (Real.log ℓ) =
          p.ε0 * ((2 * p.A0 + 10) / p.ε0 * Real.log (Real.log ℓ)) := by field_simp
      rw [h4]
      exact mul_le_mul_of_nonneg_left h1 hε0.le
    linarith


theorem bas_Kup_pos (p : Par) (hε0 : 0 < p.ε0) (hU0 : 0 ≤ p.U0) (ℓ : ℝ) (hL : 0 < Lam p ℓ) :
    0 < Kup p ℓ := by
  unfold Kup
  have := Real.rpow_pos_of_pos hL (p.A0 - 1)
  positivity

theorem bas_Kup_ge (p : Par) (hε0 : 0 < p.ε0) (hε1 : p.ε0 ≤ 1 / 10) (hA0 : 1 ≤ p.A0)
    (hU0 : 0 ≤ p.U0) (ℓ : ℝ) (hℓ : 1 ≤ ℓ) (hL : 1 ≤ Lam p ℓ) : 1 ≤ 10 * Kup p ℓ * ℓ := by
  have hK : 1 ≤ Kup p ℓ := by
    unfold Kup
    have h1 : (1 : ℝ) ≤ Lam p ℓ ^ (p.A0 - 1) := Real.one_le_rpow hL (by linarith)
    have h2 : p.ε0 ^ 2 ≤ 1 := by nlinarith
    have h3 : 0 < p.ε0 ^ 2 := by positivity
    rw [le_div_iff₀ h3]
    nlinarith
  nlinarith

theorem bas_TK (p : Par) (hε0 : 0 < p.ε0) (hε1 : p.ε0 ≤ 1 / 10) (hA0 : 1 ≤ p.A0)
    (hU0 : 0 ≤ p.U0) :
    ∀ᶠ ℓ : ℝ in atTop, (kf p ℓ : ℝ) ≤ 5 * Real.log ℓ := by
  have hC : 0 < 10 * (3 * (2 + p.U0)) * 3 ^ (p.A0 - 1) / p.ε0 ^ 2 := by positivity
  filter_upwards [bas_TA p hε0 hε1 hA0,
    bas_polylog (p.A0 - 1) (10 * (3 * (2 + p.U0)) * 3 ^ (p.A0 - 1) / p.ε0 ^ 2)
      (0.01 : ℝ) (by norm_num)] with ℓ hA hP
  obtain ⟨h1, h3, h2u, hu2⟩ := hA
  have hℓ0 : 0 < ℓ := by linarith
  have hu0 : 0 < Real.log ℓ := by linarith
  have hL3 : Lam p ℓ ≤ 3 * Real.log ℓ := by nlinarith
  have hLpos : 0 < Lam p ℓ := by linarith
  have hKpos := bas_Kup_pos p hε0 hU0 ℓ hLpos
  have hKge := bas_Kup_ge p hε0 hε1 hA0 hU0 ℓ h1.le (by linarith)
  -- 10 Kup ≤ ℓ^0.01
  have hpow : Lam p ℓ ^ (p.A0 - 1) ≤ (3 * Real.log ℓ) ^ (p.A0 - 1) :=
    Real.rpow_le_rpow hLpos.le hL3 (by linarith)
  rw [Real.mul_rpow (by norm_num) hu0.le] at hpow
  have hK10 : 10 * Kup p ℓ ≤ ℓ ^ (0.01 : ℝ) := by
    refine le_trans ?_ hP
    unfold Kup
    have h5 : 0 < p.ε0 ^ 2 := by positivity
    have : 10 * (3 * (2 + p.U0) * Lam p ℓ ^ (p.A0 - 1) / p.ε0 ^ 2) =
        10 * (3 * (2 + p.U0)) * Lam p ℓ ^ (p.A0 - 1) / p.ε0 ^ 2 := by ring
    rw [this]
    have h6 : 10 * (3 * (2 + p.U0)) * Lam p ℓ ^ (p.A0 - 1) / p.ε0 ^ 2 ≤
        10 * (3 * (2 + p.U0)) * (3 ^ (p.A0 - 1) * Real.log ℓ ^ (p.A0 - 1)) / p.ε0 ^ 2 := by
      apply div_le_div_of_nonneg_right _ h5.le
      apply mul_le_mul_of_nonneg_left hpow
      positivity
    refine h6.trans (le_of_eq ?_)
    ring
  have hy : 10 * Kup p ℓ * ℓ ≤ ℓ ^ (1.01 : ℝ) := by
    have : ℓ ^ (1.01 : ℝ) = ℓ ^ (0.01 : ℝ) * ℓ := by
      rw [show (1.01 : ℝ) = 0.01 + 1 by norm_num, Real.rpow_add_one hℓ0.ne']
    rw [this]
    exact mul_le_mul_of_nonneg_right hK10 hℓ0.le
  have hlog : Real.log (10 * Kup p ℓ * ℓ) ≤ 1.01 * Real.log ℓ := by
    have := Real.log_le_log (by linarith) hy
    rwa [Real.log_rpow hℓ0] at this
  have hceil : (⌈4 * Real.log (10 * Kup p ℓ * ℓ)⌉₊ : ℝ) ≤ ⌈4 * (1.01 * Real.log ℓ)⌉₊ := by
    exact_mod_cast Nat.ceil_mono (by linarith)
  have hc2 := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ 4 * (1.01 * Real.log ℓ))
  unfold kf
  push_cast
  linarith

theorem bas_TD (p : Par) (hε0 : 0 < p.ε0) (hε1 : p.ε0 ≤ 1 / 10) (hA0 : 1 ≤ p.A0)
    (hU0 : 0 ≤ p.U0) :
    ∀ᶠ ℓ : ℝ in atTop, 0 ≤ lDf p ℓ ∧ lDf p ℓ ≤ ℓ ^ (0.6 : ℝ) := by
  filter_upwards [bas_TA p hε0 hε1 hA0, bas_TK p hε0 hε1 hA0 hU0,
    bas_polylog (0.29 * (2 * p.A0 + 10) + 1) 3 (0.01 : ℝ) (by norm_num),
    bas_polylog 2 15 (0.01 : ℝ) (by norm_num),
    bas_polylog 0 2 (0.01 : ℝ) (by norm_num)] with ℓ hA hk hP1 hP2 hP3
  obtain ⟨h1, h3, h2u, hu2⟩ := hA
  have hℓ0 : 0 < ℓ := by linarith
  have hu0 : 0 < Real.log ℓ := by linarith
  have hL3 : Lam p ℓ ≤ 3 * Real.log ℓ := by nlinarith
  have hLpos : 0 < Lam p ℓ := by linarith
  have hXe : (Xf p ℓ) ^ (0.29 : ℝ) = ℓ ^ (0.58 : ℝ) * Real.log ℓ ^ (0.29 * (2 * p.A0 + 10)) := by
    unfold Xf
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hu0.le _), ← Real.rpow_natCast ℓ 2,
      ← Real.rpow_mul hℓ0.le, ← Real.rpow_mul hu0.le]
    congr 2
    · norm_num
    · ring
  have hk0 : (0 : ℝ) ≤ kf p ℓ := Nat.cast_nonneg _
  have hX29 : 0 ≤ (Xf p ℓ) ^ (0.29 : ℝ) := by
    rw [hXe]; positivity
  constructor
  · unfold lDf; positivity
  · unfold lDf
    rw [hXe]
    simp only [Real.rpow_zero, mul_one] at hP3
    rw [Real.rpow_two] at hP2
    have e1 : Real.log ℓ ^ (0.29 * (2 * p.A0 + 10)) * Real.log ℓ =
        Real.log ℓ ^ (0.29 * (2 * p.A0 + 10) + 1) := by
      rw [Real.rpow_add_one hu0.ne']
    have hpa : 0 ≤ Real.log ℓ ^ (0.29 * (2 * p.A0 + 10)) := Real.rpow_nonneg hu0.le _
    have hpl : 0 ≤ ℓ ^ (0.58 : ℝ) := Real.rpow_nonneg hℓ0.le _
    have t1 : ℓ ^ (0.58 : ℝ) * Real.log ℓ ^ (0.29 * (2 * p.A0 + 10)) * Lam p ℓ ≤
        ℓ ^ (0.58 : ℝ) * (Real.log ℓ ^ (0.29 * (2 * p.A0 + 10)) * (3 * Real.log ℓ)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL3 hpa) hpl
    have t2 : ℓ ^ (0.58 : ℝ) * (Real.log ℓ ^ (0.29 * (2 * p.A0 + 10)) * (3 * Real.log ℓ)) ≤
        ℓ ^ (0.58 : ℝ) * ℓ ^ (0.01 : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ hpl
      calc Real.log ℓ ^ (0.29 * (2 * p.A0 + 10)) * (3 * Real.log ℓ)
          = 3 * (Real.log ℓ ^ (0.29 * (2 * p.A0 + 10)) * Real.log ℓ) := by ring
        _ = 3 * Real.log ℓ ^ (0.29 * (2 * p.A0 + 10) + 1) := by rw [e1]
        _ ≤ ℓ ^ (0.01 : ℝ) := hP1
    have t3 : (kf p ℓ : ℝ) * Lam p ℓ ≤ 15 * Real.log ℓ ^ 2 := by
      calc (kf p ℓ : ℝ) * Lam p ℓ ≤ (5 * Real.log ℓ) * (3 * Real.log ℓ) :=
            mul_le_mul hk hL3 hLpos.le (by positivity)
        _ = 15 * Real.log ℓ ^ 2 := by ring
    have t4 : ℓ ^ (0.58 : ℝ) * ℓ ^ (0.01 : ℝ) = ℓ ^ (0.59 : ℝ) := by
      rw [← Real.rpow_add hℓ0]; norm_num
    have t5 : ℓ ^ (0.59 : ℝ) * 2 ≤ ℓ ^ (0.6 : ℝ) := by
      have : ℓ ^ (0.6 : ℝ) = ℓ ^ (0.59 : ℝ) * ℓ ^ (0.01 : ℝ) := by
        rw [← Real.rpow_add hℓ0]; norm_num
      rw [this]
      exact mul_le_mul_of_nonneg_left hP3 (Real.rpow_nonneg hℓ0.le _)
    have t6 : ℓ ^ (0.01 : ℝ) ≤ ℓ ^ (0.59 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1.le (by norm_num)
    nlinarith

theorem bas_TJ (p : Par) (hε0 : 0 < p.ε0) (hε1 : p.ε0 ≤ 1 / 10) (hA0 : 1 ≤ p.A0)
    (hU0 : 0 ≤ p.U0) :
    ∀ᶠ ℓ : ℝ in atTop, Jf p ℓ ≤ 2 * ℓ := by
  filter_upwards [bas_TA p hε0 hε1 hA0, bas_TD p hε0 hε1 hA0 hU0,
    bas_polylog 0 4 (0.4 : ℝ) (by norm_num), bas_polylog 1 4 (1 / 2 : ℝ) (by norm_num),
    eventually_ge_atTop (Real.log (10 ^ 6))] with ℓ hA hD hP1 hP2 hL6
  obtain ⟨h1, h3, h2u, hu2⟩ := hA
  obtain ⟨hD0, hD1⟩ := hD
  have hℓ0 : 0 < ℓ := by linarith
  have hLpos : 0 < Lam p ℓ := by linarith
  simp only [Real.rpow_zero, mul_one] at hP1
  simp only [Real.rpow_one] at hP2
  have e1 : ℓ ^ (0.6 : ℝ) * 4 ≤ ℓ := by
    have : ℓ = ℓ ^ (0.6 : ℝ) * ℓ ^ (0.4 : ℝ) := by
      rw [← Real.rpow_add hℓ0]; norm_num
    calc ℓ ^ (0.6 : ℝ) * 4 ≤ ℓ ^ (0.6 : ℝ) * ℓ ^ (0.4 : ℝ) :=
          mul_le_mul_of_nonneg_left hP1 (Real.rpow_nonneg hℓ0.le _)
      _ = ℓ := this.symm
  have e2 : 4 * Real.log ℓ ≤ ℓ := by
    have : ℓ ^ (1 / 2 : ℝ) ≤ ℓ := by
      calc ℓ ^ (1 / 2 : ℝ) ≤ ℓ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1.le (by norm_num)
        _ = ℓ := Real.rpow_one ℓ
    linarith
  have e3 : (1 - 3 * p.ε0) * ℓ / Lam p ℓ ≤ ℓ / 6 := by
    have : (1 - 3 * p.ε0) * ℓ / Lam p ℓ ≤ ℓ / Lam p ℓ := by
      apply div_le_div_of_nonneg_right _ hLpos.le
      nlinarith
    refine this.trans ?_
    rw [div_le_div_iff₀ hLpos (by norm_num)]
    nlinarith
  have hL6' : Real.log ((10 : ℝ) ^ 6) ≤ ℓ := by simpa using hL6
  have : Jf p ℓ = Real.log ((10 : ℝ) ^ 6) + lDf p ℓ + Real.log ℓ + (1 - 3 * p.ε0) * ℓ / Lam p ℓ := rfl
  rw [this]
  have q1 : lDf p ℓ ≤ ℓ / 4 := by linarith
  have q2 : Real.log ℓ ≤ ℓ / 4 := by linarith
  have q3 := add_le_add (add_le_add (add_le_add hL6' q1) q2) e3
  have q4 : ℓ + ℓ / 4 + ℓ / 4 + ℓ / 6 ≤ 2 * ℓ := by linarith
  exact q3.trans q4


theorem basic1 (p : Par) (hε0 : 0 < p.ε0) (hε1 : p.ε0 ≤ 1 / 10) (hA0 : 1 ≤ p.A0)
    (hC1 : 1 ≤ p.C1) (hU0 : 0 ≤ p.U0) :
    ∀ᶠ ℓ : ℝ in Filter.atTop, 1 ≤ Real.log ℓ ∧ 16 ≤ Xf p ℓ ∧ p.X0 ≤ Xf p ℓ ∧ p.X1 ≤ Xf p ℓ ∧
      2 * Real.log ℓ ≤ Lam p ℓ ∧ Lam p ℓ ≤ (2 + p.ε0) * Real.log ℓ := by
  filter_upwards [bas_TA p hε0 hε1 hA0, eventually_ge_atTop (max 16 (max p.X0 p.X1))]
    with ℓ hA hℓ
  obtain ⟨h1, h3, h2u, hu2⟩ := hA
  have hX := bas_Xf_ge p hA0 ℓ h1 (by linarith)
  have hl : ℓ ≤ ℓ ^ 2 := by nlinarith
  have a1 : (16 : ℝ) ≤ ℓ := le_trans (le_max_left _ _) hℓ
  have a2 : p.X0 ≤ ℓ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hℓ
  have a3 : p.X1 ≤ ℓ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hℓ
  refine ⟨by linarith, by linarith, by linarith, by linarith, h2u, hu2⟩

theorem basic2 (p : Par) (hε0 : 0 < p.ε0) (hε1 : p.ε0 ≤ 1 / 10) (hA0 : 1 ≤ p.A0)
    (hC1 : 1 ≤ p.C1) (hU0 : 0 ≤ p.U0) :
    ∀ᶠ ℓ : ℝ in Filter.atTop, (kf p ℓ : ℝ) ≤ 5 * Real.log ℓ :=
  bas_TK p hε0 hε1 hA0 hU0

theorem basic3 (p : Par) (hε0 : 0 < p.ε0) (hε1 : p.ε0 ≤ 1 / 10) (hA0 : 1 ≤ p.A0)
    (hC1 : 1 ≤ p.C1) (hU0 : 0 ≤ p.U0) :
    ∀ᶠ ℓ : ℝ in Filter.atTop, 0 ≤ lDf p ℓ ∧ lDf p ℓ ≤ ℓ ^ (0.6 : ℝ) :=
  bas_TD p hε0 hε1 hA0 hU0

theorem basic4 (p : Par) (hε0 : 0 < p.ε0) (hε1 : p.ε0 ≤ 1 / 10) (hA0 : 1 ≤ p.A0)
    (hC1 : 1 ≤ p.C1) (hU0 : 0 ≤ p.U0) :
    ∀ᶠ ℓ : ℝ in Filter.atTop, Jf p ℓ ≤ 2 * ℓ :=
  bas_TJ p hε0 hε1 hA0 hU0

theorem nf_l1 (p : Par) (hε0 : 0 < p.ε0) (hε1 : p.ε0 ≤ 1 / 10) (hA0 : 1 ≤ p.A0)
    (hC1 : 1 ≤ p.C1) (hU0 : 0 ≤ p.U0) : ∀ᶠ ℓ : ℝ in Filter.atTop, 1 ≤ Real.log ℓ := by
  filter_upwards [basic1 p hε0 hε1 hA0 hC1 hU0] with ℓ h
  exact h.1

theorem nf_hX (p : Par) (hε0 : 0 < p.ε0) (hε1 : p.ε0 ≤ 1 / 10) (hA0 : 1 ≤ p.A0)
    (hC1 : 1 ≤ p.C1) (hU0 : 0 ≤ p.U0) :
    ∀ᶠ ℓ : ℝ in Filter.atTop, 16 ≤ Xf p ℓ ∧ p.X0 ≤ Xf p ℓ ∧ p.X1 ≤ Xf p ℓ := by
  filter_upwards [basic1 p hε0 hε1 hA0 hC1 hU0] with ℓ h
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩

theorem nf_hLam (p : Par) (hε0 : 0 < p.ε0) (hε1 : p.ε0 ≤ 1 / 10) (hA0 : 1 ≤ p.A0)
    (hC1 : 1 ≤ p.C1) (hU0 : 0 ≤ p.U0) :
    ∀ᶠ ℓ : ℝ in Filter.atTop, 2 * Real.log ℓ ≤ Lam p ℓ ∧ Lam p ℓ ≤ (2 + p.ε0) * Real.log ℓ := by
  filter_upwards [basic1 p hε0 hε1 hA0 hC1 hU0] with ℓ h
  exact ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩

theorem nf_hk (p : Par) (hε0 : 0 < p.ε0) (hε1 : p.ε0 ≤ 1 / 10) (hA0 : 1 ≤ p.A0)
    (hC1 : 1 ≤ p.C1) (hU0 : 0 ≤ p.U0) :
    ∀ᶠ ℓ : ℝ in Filter.atTop, (kf p ℓ : ℝ) ≤ 5 * Real.log ℓ :=
  basic2 p hε0 hε1 hA0 hC1 hU0

theorem nf_hk2 (p : Par) (hε0 : 0 < p.ε0) (hε1 : p.ε0 ≤ 1 / 10) (hA0 : 1 ≤ p.A0)
    (hC1 : 1 ≤ p.C1) (hU0 : 0 ≤ p.U0) :
    ∀ᶠ ℓ : ℝ in Filter.atTop, 12 * (kf p ℓ : ℝ) * (kf p ℓ : ℝ) * Lam p ℓ ≤ Xf p ℓ := by
  filter_upwards [bas_TA p hε0 hε1 hA0, bas_TK p hε0 hε1 hA0 hU0,
    bas_polylog 3 900 2 (by norm_num)] with ℓ hA hk hP
  obtain ⟨h1, h3, h2u, hu2⟩ := hA
  have hu0 : 0 < Real.log ℓ := by linarith
  have hL3 : Lam p ℓ ≤ 3 * Real.log ℓ := by nlinarith
  have hLpos : 0 < Lam p ℓ := by linarith
  have hX := bas_Xf_ge p hA0 ℓ h1 (by linarith)
  have hk0 : (0 : ℝ) ≤ kf p ℓ := Nat.cast_nonneg _
  have e1 : (12 : ℝ) * (kf p ℓ : ℝ) * (kf p ℓ : ℝ) * Lam p ℓ ≤
      12 * (5 * Real.log ℓ) * (5 * Real.log ℓ) * (3 * Real.log ℓ) := by
    apply mul_le_mul _ hL3 hLpos.le (by positivity)
    apply mul_le_mul _ hk hk0 (by positivity)
    exact mul_le_mul_of_nonneg_left hk (by norm_num)
  have e2 : (900 : ℝ) * Real.log ℓ ^ (3 : ℝ) = 900 * Real.log ℓ ^ 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have e3 : ℓ ^ (2 : ℝ) = ℓ ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [e2, e3] at hP
  nlinarith

theorem nf_hD (p : Par) (hε0 : 0 < p.ε0) (hε1 : p.ε0 ≤ 1 / 10) (hA0 : 1 ≤ p.A0)
    (hC1 : 1 ≤ p.C1) (hU0 : 0 ≤ p.U0) :
    ∀ᶠ ℓ : ℝ in Filter.atTop, Xf p ℓ ≤ Df p ℓ := by
  filter_upwards [bas_TA p hε0 hε1 hA0] with ℓ hA
  obtain ⟨h1, h3, h2u, hu2⟩ := hA
  have hu0 : 0 < Real.log ℓ := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hLpos : 0 < Lam p ℓ := by linarith
  have hXpos : 0 < Xf p ℓ := by
    unfold Xf; exact mul_pos (by positivity) (Real.rpow_pos_of_pos hu0 _)
  unfold Df
  rw [← Real.log_le_iff_le_exp hXpos]
  have hX29 : 0 ≤ (Xf p ℓ) ^ (0.29 : ℝ) := Real.rpow_nonneg hXpos.le _
  have hk1 : (1 : ℝ) ≤ kf p ℓ := by
    unfold kf; push_cast; linarith [(Nat.cast_nonneg (⌈4 * Real.log (10 * Kup p ℓ * ℓ)⌉₊) : (0:ℝ) ≤ _)]
  unfold lDf
  have : Real.log (Xf p ℓ) = Lam p ℓ := rfl
  rw [this]
  nlinarith

theorem bas_077 : (0.77 : ℝ) ≤ Real.exp (-(1 / 4)) := by
  have hy : Real.exp (1 / 4) ^ 4 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hy0 : 0 < Real.exp (1 / 4) := Real.exp_pos _
  have hyle : Real.exp (1 / 4) ≤ 1.298 := by
    by_contra h
    push_neg at h
    have h4 : (1.298 : ℝ) ^ 4 < Real.exp (1 / 4) ^ 4 := by gcongr
    rw [hy] at h4
    have hnum : (2.8 : ℝ) < 1.298 ^ 4 := by norm_num
    have := Real.exp_one_lt_d9
    linarith
  have hz : 0 < Real.exp (-(1 / 4)) := Real.exp_pos _
  have hzy : Real.exp (-(1 / 4)) * Real.exp (1 / 4) = 1 := by
    rw [← Real.exp_add]; simp
  nlinarith [mul_nonneg hz.le (sub_nonneg.2 hyle)]

/-- (statement of stubs.lean plus the hypothesis `p.ε0 ≤ 1/10`) -/
theorem kf_spec (p : Par) (hε0 : 0 < p.ε0) (hε1 : p.ε0 ≤ 1 / 10) (hA0 : 1 ≤ p.A0)
    (hU0 : 0 ≤ p.U0) (ℓ : ℝ) (hℓ : 1 ≤ ℓ) (hL : 1 ≤ Lam p ℓ) :
    9 / 2 * Kup p ℓ * (0.77 : ℝ) ^ kf p ℓ * ℓ ≤ 1 / 2 := by
  have hKpos := bas_Kup_pos p hε0 hU0 ℓ (by linarith)
  have hℓ0 : 0 < ℓ := by linarith
  have hy1 := bas_Kup_ge p hε0 hε1 hA0 hU0 ℓ hℓ hL
  have hy0 : 0 < 10 * Kup p ℓ * ℓ := by positivity
  have hlog0 : 0 ≤ Real.log (10 * Kup p ℓ * ℓ) := Real.log_nonneg hy1
  have hn : Real.log (10 * Kup p ℓ * ℓ) ≤
      (⌈4 * Real.log (10 * Kup p ℓ * ℓ)⌉₊ : ℝ) / 4 := by
    have := Nat.le_ceil (4 * Real.log (10 * Kup p ℓ * ℓ))
    linarith
  have h77 := bas_077
  have h1 : (0.77 : ℝ) ^ kf p ℓ ≤ (0.77 : ℝ) ^ ⌈4 * Real.log (10 * Kup p ℓ * ℓ)⌉₊ := by
    unfold kf
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ _)
  have h2 : (0.77 : ℝ) ^ ⌈4 * Real.log (10 * Kup p ℓ * ℓ)⌉₊ ≤
      (Real.exp (-(1 / 4))) ^ ⌈4 * Real.log (10 * Kup p ℓ * ℓ)⌉₊ := by gcongr
  have h3 : (Real.exp (-(1 / 4))) ^ ⌈4 * Real.log (10 * Kup p ℓ * ℓ)⌉₊ =
      Real.exp (-((⌈4 * Real.log (10 * Kup p ℓ * ℓ)⌉₊ : ℝ) / 4)) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h4 : Real.exp (-((⌈4 * Real.log (10 * Kup p ℓ * ℓ)⌉₊ : ℝ) / 4)) ≤
      Real.exp (-Real.log (10 * Kup p ℓ * ℓ)) := Real.exp_le_exp.2 (by linarith)
  have h5 : Real.exp (-Real.log (10 * Kup p ℓ * ℓ)) = 1 / (10 * Kup p ℓ * ℓ) := by
    rw [Real.exp_neg, Real.exp_log hy0, one_div]
  have h6 : (0.77 : ℝ) ^ kf p ℓ ≤ 1 / (10 * Kup p ℓ * ℓ) := by
    rw [← h5]; exact h1.trans (h2.trans (h3.le.trans h4))
  have h7 : 9 / 2 * Kup p ℓ * (0.77 : ℝ) ^ kf p ℓ * ℓ ≤
      9 / 2 * Kup p ℓ * (1 / (10 * Kup p ℓ * ℓ)) * ℓ := by
    gcongr
  refine h7.trans ?_
  have : 9 / 2 * Kup p ℓ * (1 / (10 * Kup p ℓ * ℓ)) * ℓ = 9 / 20 := by
    field_simp
    norm_num
  rw [this]; norm_num

theorem Jf_exp (p : Par) (ℓ : ℝ) (hℓ : 0 < ℓ) (hL : 0 < Lam p ℓ) :
    Real.exp (Jf p ℓ) = 10 ^ 6 * Df p ℓ * ℓ / hf p ℓ := by
  unfold Jf Df hf
  rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), Real.exp_log hℓ,
    Real.exp_neg]
  have : Real.exp ((1 - 3 * p.ε0) * ℓ / Lam p ℓ) ≠ 0 := (Real.exp_pos _).ne'
  field_simp

theorem Jf_ge (p : Par) (hε1 : p.ε0 ≤ 1 / 10) (ℓ : ℝ) (hℓ : 1 ≤ ℓ) (hL : 0 < Lam p ℓ) :
    4 ≤ Jf p ℓ := by
  have hu : 0 ≤ Real.log ℓ := Real.log_nonneg hℓ
  have hX : 0 ≤ Xf p ℓ := by
    unfold Xf; exact mul_nonneg (by positivity) (Real.rpow_nonneg hu _)
  have hD : 0 ≤ lDf p ℓ := by
    unfold lDf
    have := Real.rpow_nonneg hX (0.29 : ℝ)
    have : (0 : ℝ) ≤ kf p ℓ := Nat.cast_nonneg _
    positivity
  have hZ : 0 ≤ (1 - 3 * p.ε0) * ℓ / Lam p ℓ := by
    apply div_nonneg _ hL.le
    apply mul_nonneg _ (by linarith)
    linarith
  have h4 : (4 : ℝ) ≤ Real.log ((10 : ℝ) ^ 6) := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have h27 : Real.exp 1 ≤ 2.72 := by
      have := Real.exp_one_lt_d9
      linarith
    have h1 : Real.exp (4 : ℝ) = Real.exp 1 ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    calc Real.exp 1 ^ 4 ≤ 2.72 ^ 4 := by gcongr
      _ ≤ 10 ^ 6 := by norm_num
  have e : Jf p ℓ = Real.log ((10 : ℝ) ^ 6) + lDf p ℓ + Real.log ℓ +
      (1 - 3 * p.ε0) * ℓ / Lam p ℓ := rfl
  rw [e]
  have q := add_le_add (add_le_add (add_le_add h4 hD) hu) hZ
  linarith [q]

end CarmichaelShort.T11

theorem solution (p : T11.Par) (hε0 : 0 < p.ε0) (hε1 : p.ε0 ≤ 1 / 10) (hA0 : 1 ≤ p.A0)
    (hU0 : 0 ≤ p.U0) (ℓ : ℝ) (hℓ : 1 ≤ ℓ) (hL : 1 ≤ T11.Lam p ℓ) :
    9 / 2 * T11.Kup p ℓ * (0.77 : ℝ) ^ T11.kf p ℓ * ℓ ≤ 1 / 2 :=
  T11.kf_spec p hε0 hε1 hA0 hU0 ℓ hℓ hL
