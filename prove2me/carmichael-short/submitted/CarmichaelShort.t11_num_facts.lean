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


namespace CarmichaelShort.T11

theorem nfb_ev_polylog (A : ℝ) (j : ℕ) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ X : ℝ in Filter.atTop, A * (Real.log X) ^ j ≤ X ^ s := by
  have hA1 : 0 < |A| + 1 := by positivity
  have hne : |A| + 1 ≠ 0 := hA1.ne'
  have h := (isLittleO_log_rpow_rpow_atTop (j : ℝ) hs).bound (c := 1 / (|A| + 1)) (by positivity)
  filter_upwards [h, Filter.eventually_gt_atTop (1 : ℝ)] with X hX hX1
  have hl : 0 ≤ Real.log X := Real.log_nonneg hX1.le
  have hX0 : 0 ≤ X := by linarith
  change ‖Real.log X ^ (j : ℝ)‖ ≤ 1 / (|A| + 1) * ‖X ^ s‖ at hX
  have e1 : ‖Real.log X ^ (j : ℝ)‖ = Real.log X ^ j := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hl _), Real.rpow_natCast]
  have e2 : ‖X ^ s‖ = X ^ s := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hX0 _)]
  rw [e1, e2] at hX
  have hp : 0 ≤ Real.log X ^ j := pow_nonneg hl j
  calc A * Real.log X ^ j ≤ |A| * Real.log X ^ j :=
        mul_le_mul_of_nonneg_right (le_abs_self A) hp
    _ ≤ (|A| + 1) * Real.log X ^ j := by nlinarith
    _ ≤ (|A| + 1) * (1 / (|A| + 1) * X ^ s) := mul_le_mul_of_nonneg_left hX hA1.le
    _ = X ^ s := by field_simp

/-- `P(ℓ) = (ℓ^0.6 + u² + 1) u`, `u = log ℓ`. -/
theorem nfb_master (c : ℝ) : ∀ᶠ ℓ : ℝ in Filter.atTop,
    c * ((ℓ ^ (0.6 : ℝ) + (Real.log ℓ) ^ 2 + 1) * Real.log ℓ) ≤ ℓ := by
  have h1 := nfb_ev_polylog (3 * (|c| + 1)) 1 (s := 0.4) (by norm_num)
  have h3 := nfb_ev_polylog (3 * (|c| + 1)) 3 (s := 1 / 2) (by norm_num)
  filter_upwards [h1, h3, Filter.eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with ℓ h1 h3 hℓ hu
  have hℓ0 : 0 < ℓ := by linarith
  have hr6 : 0 ≤ ℓ ^ (0.6 : ℝ) := Real.rpow_nonneg hℓ0.le _
  have e1 : ℓ ^ (0.6 : ℝ) * ℓ ^ (0.4 : ℝ) = ℓ := by
    rw [← Real.rpow_add hℓ0]; norm_num
  have e2 : ℓ ^ (0.4 : ℝ) ≤ ℓ := by
    calc ℓ ^ (0.4 : ℝ) ≤ ℓ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hℓ.le (by norm_num)
      _ = ℓ := Real.rpow_one ℓ
  have e3 : ℓ ^ (1 / 2 : ℝ) ≤ ℓ := by
    calc ℓ ^ (1 / 2 : ℝ) ≤ ℓ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hℓ.le (by norm_num)
      _ = ℓ := Real.rpow_one ℓ
  simp only [pow_one] at h1
  set u := Real.log ℓ with hu_def
  have hc : |c| + 1 > 0 := by positivity
  have hcle : c ≤ |c| := le_abs_self c
  -- the three terms
  have t1 : |c| * (ℓ ^ (0.6 : ℝ) * u) * 3 ≤ ℓ := by
    have : (3 * (|c| + 1) * u) * ℓ ^ (0.6 : ℝ) ≤ ℓ ^ (0.4 : ℝ) * ℓ ^ (0.6 : ℝ) :=
      mul_le_mul_of_nonneg_right h1 hr6
    nlinarith [mul_nonneg hr6 (by linarith : (0:ℝ) ≤ u), abs_nonneg c]
  have t2 : |c| * u ^ 3 * 3 ≤ ℓ := by
    nlinarith [pow_pos (by linarith : (0:ℝ) < u) 3, abs_nonneg c]
  have t3 : |c| * u * 3 ≤ ℓ := by
    nlinarith [abs_nonneg c]
  have hexp : c * ((ℓ ^ (0.6 : ℝ) + u ^ 2 + 1) * u) ≤ |c| * ((ℓ ^ (0.6 : ℝ) + u ^ 2 + 1) * u) :=
    mul_le_mul_of_nonneg_right hcle (by positivity)
  nlinarith [abs_nonneg c]

end CarmichaelShort.T11

namespace CarmichaelShort.T11

theorem nfb_log_le_six (x : ℝ) (hx : 0 < x) (h : x ≤ 168) : Real.log x ≤ 6 := by
  rw [Real.log_le_iff_le_exp hx]
  have h1 : Real.exp (6 : ℝ) = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
  have h27 : (2.7 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
  rw [h1]
  calc x ≤ 168 := h
    _ ≤ 2.7 ^ 6 := by norm_num
    _ ≤ Real.exp 1 ^ 6 := by gcongr

theorem nfb_w_ge (ℓ Λ u S : ℝ) (hΛ0 : 0 < Λ) (hΛ : Λ ≤ 2.1 * u) (hS : 0 ≤ S)
    (h : 2.1 * u * S ≤ ℓ) : S ≤ ℓ / Λ := by
  rw [le_div_iff₀ hΛ0]
  calc S * Λ ≤ S * (2.1 * u) := by gcongr
    _ = 2.1 * u * S := by ring
    _ ≤ ℓ := h

theorem nfb_T_abs (J h ℓ : ℝ) (hJ4 : 4 ≤ J) (hJ : J ≤ 2 * ℓ) (hh0 : 0 < h) (hh1 : h ≤ 1) :
    1 ≤ 2 * Real.pi ^ 2 * J ^ 2 / (3 * h) ∧ 2 * Real.pi ^ 2 * J ^ 2 / (3 * h) ≤ 28 * ℓ ^ 2 / h := by
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d2
  have hπ2 : 9 ≤ Real.pi ^ 2 := by nlinarith
  have hπ2' : Real.pi ^ 2 ≤ 9.93 := by nlinarith
  have hJ2 : 16 ≤ J ^ 2 := by nlinarith
  have hJ2' : J ^ 2 ≤ 4 * ℓ ^ 2 := by nlinarith
  constructor
  · rw [le_div_iff₀ (by positivity)]
    have : 9 * 16 ≤ Real.pi ^ 2 * J ^ 2 := mul_le_mul hπ2 hJ2 (by norm_num) (by positivity)
    nlinarith
  · rw [div_le_div_iff₀ (by positivity) hh0]
    have h1 : Real.pi ^ 2 * J ^ 2 ≤ 9.93 * (4 * ℓ ^ 2) :=
      mul_le_mul hπ2' hJ2' (by positivity) (by norm_num)
    nlinarith

theorem nfb_log_abs (T D ℓ lD a h : ℝ) (hT1 : 1 ≤ T) (hT : T ≤ 28 * ℓ ^ 2 / h)
    (hh : h = Real.exp (-a)) (hD : D = Real.exp lD) (hℓ : 0 < ℓ) :
    Real.log (3 * D * (1 + T)) ≤ 6 + 2 * Real.log ℓ + lD + a ∧
      Real.log (4 * T * D * ℓ) ≤ 6 + 3 * Real.log ℓ + lD + a := by
  have hTe : T ≤ 28 * ℓ ^ 2 * Real.exp a := by
    rw [hh, Real.exp_neg, div_inv_eq_mul] at hT; exact hT
  have hDpos : 0 < D := by rw [hD]; exact Real.exp_pos _
  have hexp : Real.exp (lD + a) = D * Real.exp a := by rw [Real.exp_add, hD]
  have hY : 0 < Real.exp (lD + a) := Real.exp_pos _
  constructor
  · have h1 : 3 * D * (1 + T) ≤ 168 * ℓ ^ 2 * Real.exp (lD + a) := by
      rw [hexp]
      have : D * T ≤ D * (28 * ℓ ^ 2 * Real.exp a) := mul_le_mul_of_nonneg_left hTe hDpos.le
      nlinarith
    have hpos : 0 < 3 * D * (1 + T) := by positivity
    calc Real.log (3 * D * (1 + T)) ≤ Real.log (168 * ℓ ^ 2 * Real.exp (lD + a)) :=
          Real.log_le_log hpos h1
      _ = Real.log 168 + 2 * Real.log ℓ + (lD + a) := by
          rw [Real.log_mul (by positivity) hY.ne', Real.log_mul (by norm_num) (by positivity),
            Real.log_pow, Real.log_exp]
          push_cast; ring
      _ ≤ 6 + 2 * Real.log ℓ + lD + a := by
          have := nfb_log_le_six 168 (by norm_num) le_rfl
          linarith
  · have h1 : 4 * T * D * ℓ ≤ 168 * ℓ ^ 3 * Real.exp (lD + a) := by
      rw [hexp]
      have : D * T ≤ D * (28 * ℓ ^ 2 * Real.exp a) := mul_le_mul_of_nonneg_left hTe hDpos.le
      have h2 : 4 * T * D * ℓ = 4 * ℓ * (D * T) := by ring
      rw [h2]
      have h3 : 4 * ℓ * (D * T) ≤ 4 * ℓ * (D * (28 * ℓ ^ 2 * Real.exp a)) :=
        mul_le_mul_of_nonneg_left this (by positivity)
      nlinarith [Real.exp_pos a, pow_pos hℓ 3, mul_pos hDpos (Real.exp_pos a),
        mul_pos (pow_pos hℓ 3) (mul_pos hDpos (Real.exp_pos a))]
    have hpos : 0 < 4 * T * D * ℓ := by positivity
    calc Real.log (4 * T * D * ℓ) ≤ Real.log (168 * ℓ ^ 3 * Real.exp (lD + a)) :=
          Real.log_le_log hpos h1
      _ = Real.log 168 + 3 * Real.log ℓ + (lD + a) := by
          rw [Real.log_mul (by positivity) hY.ne', Real.log_mul (by norm_num) (by positivity),
            Real.log_pow, Real.log_exp]
          push_cast; ring
      _ ≤ 6 + 3 * Real.log ℓ + lD + a := by
          have := nfb_log_le_six 168 (by norm_num) le_rfl
          linarith

/-- `hM2`. -/
theorem nfb_M2_abs (C4 M : ℝ) (hM : (10 * |C4| + 1) ^ 8 ≤ M) :
    C4 * M ^ (-(1 / 8 : ℝ)) ≤ 1 / 10 := by
  have ha : (1 : ℝ) ≤ 10 * |C4| + 1 := by linarith [abs_nonneg C4]
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM
  have h1 : (10 * |C4| + 1) ≤ M ^ (1 / 8 : ℝ) := by
    have := Real.rpow_le_rpow (by positivity) hM (by norm_num : (0:ℝ) ≤ 1 / 8)
    have e : ((10 * |C4| + 1) ^ 8) ^ (1 / 8 : ℝ) = 10 * |C4| + 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    rwa [e] at this
  have hpos : 0 < M ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hM0 _
  have e2 : M ^ (-(1 / 8 : ℝ)) = (M ^ (1 / 8 : ℝ))⁻¹ := Real.rpow_neg hM0.le _
  rw [e2]
  have h3 : (M ^ (1 / 8 : ℝ))⁻¹ ≤ (10 * |C4| + 1)⁻¹ := inv_anti₀ (by linarith) h1
  have h4 : C4 * (M ^ (1 / 8 : ℝ))⁻¹ ≤ |C4| * (10 * |C4| + 1)⁻¹ := by
    calc C4 * (M ^ (1 / 8 : ℝ))⁻¹ ≤ |C4| * (M ^ (1 / 8 : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_right (le_abs_self C4) (by positivity)
      _ ≤ |C4| * (10 * |C4| + 1)⁻¹ := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
  have h5 : |C4| * (10 * |C4| + 1)⁻¹ ≤ 1 / 10 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  linarith

/-- the correction inequality (`hcorr`) -/
theorem nfb_corr_abs (C1 A0 ε ℓ u Λ L3 : ℝ) (hε : 0 < ε) (hC1 : 1 ≤ C1) (hA0 : 1 ≤ A0)
    (hu : 1 ≤ u) (hΛ0 : 0 < Λ) (hΛ : Λ ≤ 3 * u) (hL3 : L3 ≤ 2 * ℓ / Λ) (hℓ : 0 < ℓ)
    (hK : 2 * 10 ^ 4 * C1 * (3 : ℝ) ^ (A0 + 1) / ε ^ 2 ≤ u) :
    10 ^ 4 * C1 * (Real.sqrt (ℓ ^ 2 * u ^ (2 * A0 + 10)) * Λ ^ 2 * L3) ≤
      ε ^ 2 * (ℓ ^ 2 * u ^ (2 * A0 + 10) / Λ ^ A0) := by
  have hu0 : 0 < u := by linarith
  set q := u ^ (A0 + 5) with hq
  have hqpos : 0 < q := Real.rpow_pos_of_pos hu0 _
  have e : u ^ (2 * A0 + 10) = q ^ 2 := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
    congr 1; push_cast; ring
  have hsq : Real.sqrt (ℓ ^ 2 * u ^ (2 * A0 + 10)) = ℓ * q := by
    rw [e, ← mul_pow]; exact Real.sqrt_sq (by positivity)
  rw [hsq, e]
  have hG : 0 < Λ ^ A0 := Real.rpow_pos_of_pos hΛ0 _
  -- key: Λ * Λ^A0 ≤ 3^(A0+1) u^(A0+1)
  have hkey : Λ * Λ ^ A0 ≤ (3 : ℝ) ^ (A0 + 1) * u ^ (A0 + 1) := by
    have h1 : Λ * Λ ^ A0 = Λ ^ (A0 + 1) := by
      rw [Real.rpow_add_one hΛ0.ne', mul_comm]
    rw [h1, ← Real.mul_rpow (by norm_num) hu0.le]
    exact Real.rpow_le_rpow hΛ0.le hΛ (by linarith)
  have hq2 : q = u ^ (A0 + 1) * u ^ 4 := by
    rw [hq, show (A0 + 5) = (A0 + 1) + ((4 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_add hu0, Real.rpow_natCast]
  have hu4 : u ≤ u ^ 4 := by
    calc u = u ^ 1 := (pow_one u).symm
      _ ≤ u ^ 4 := pow_le_pow_right₀ hu (by norm_num)
  have hε2 : 0 < ε ^ 2 := by positivity
  have hK' : 2 * 10 ^ 4 * C1 * (3 : ℝ) ^ (A0 + 1) ≤ ε ^ 2 * u ^ 4 := by
    rw [div_le_iff₀ hε2] at hK
    nlinarith
  have h3A : 0 < (3 : ℝ) ^ (A0 + 1) := by positivity
  have hmain : 2 * 10 ^ 4 * C1 * (Λ * Λ ^ A0) ≤ ε ^ 2 * q := by
    have hC1' : 0 ≤ 2 * 10 ^ 4 * C1 := by positivity
    calc 2 * 10 ^ 4 * C1 * (Λ * Λ ^ A0) ≤ 2 * 10 ^ 4 * C1 * ((3 : ℝ) ^ (A0 + 1) * u ^ (A0 + 1)) :=
          mul_le_mul_of_nonneg_left hkey hC1'
      _ = (2 * 10 ^ 4 * C1 * (3 : ℝ) ^ (A0 + 1)) * u ^ (A0 + 1) := by ring
      _ ≤ (ε ^ 2 * u ^ 4) * u ^ (A0 + 1) :=
          mul_le_mul_of_nonneg_right hK' (Real.rpow_nonneg hu0.le _)
      _ = ε ^ 2 * q := by rw [hq2]; ring
  -- LHS ≤ 2·10^4 C1 ℓ² q Λ
  have hL : 10 ^ 4 * C1 * (ℓ * q * Λ ^ 2 * L3) ≤ 10 ^ 4 * C1 * (ℓ * q * Λ ^ 2 * (2 * ℓ / Λ)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul_of_nonneg_left hL3 (by positivity)
  have hL' : 10 ^ 4 * C1 * (ℓ * q * Λ ^ 2 * (2 * ℓ / Λ)) = 2 * 10 ^ 4 * C1 * ℓ ^ 2 * q * Λ := by
    field_simp
  refine hL.trans ?_
  rw [hL']
  rw [show ε ^ 2 * (ℓ ^ 2 * q ^ 2 / Λ ^ A0) = ε ^ 2 * q * (ℓ ^ 2 * q) / Λ ^ A0 by ring,
    le_div_iff₀ hG]
  have hℓq : 0 ≤ ℓ ^ 2 * q := by positivity
  calc 2 * 10 ^ 4 * C1 * ℓ ^ 2 * q * Λ * Λ ^ A0 =
        (2 * 10 ^ 4 * C1 * (Λ * Λ ^ A0)) * (ℓ ^ 2 * q) := by ring
    _ ≤ (ε ^ 2 * q) * (ℓ ^ 2 * q) := mul_le_mul_of_nonneg_right hmain hℓq

end CarmichaelShort.T11

namespace CarmichaelShort.T11

structure NfbB (p : Par) (ℓ : ℝ) : Prop where
  hℓ : 2 ≤ ℓ
  hu : 1 ≤ Real.log ℓ
  hΛ0 : 2 * Real.log ℓ ≤ Lam p ℓ
  hΛ1 : Lam p ℓ ≤ (2 + p.ε0) * Real.log ℓ
  hk1 : 1 ≤ (kf p ℓ : ℝ)
  hk2 : (kf p ℓ : ℝ) ≤ 5 * Real.log ℓ
  hlD0 : 0 ≤ lDf p ℓ
  hlD1 : lDf p ℓ ≤ ℓ ^ (0.6 : ℝ)
  hJ4 : 4 ≤ Jf p ℓ
  hJ2 : Jf p ℓ ≤ 2 * ℓ

theorem nfb_B (p : Par) (hε0 : 0 < p.ε0) (hε1 : p.ε0 ≤ 1 / 10) (hA0 : 1 ≤ p.A0)
    (hC1 : 1 ≤ p.C1) (hU0 : 0 ≤ p.U0) : ∀ᶠ ℓ : ℝ in Filter.atTop, NfbB p ℓ := by
  filter_upwards [basic1 p hε0 hε1 hA0 hC1 hU0, basic2 p hε0 hε1 hA0 hC1 hU0,
    basic3 p hε0 hε1 hA0 hC1 hU0, basic4 p hε0 hε1 hA0 hC1 hU0,
    Filter.eventually_ge_atTop (2 : ℝ)] with ℓ h1 h2 h3 h4 hℓ
  obtain ⟨hu, -, -, -, hL0, hL1⟩ := h1
  have hLpos : 0 < Lam p ℓ := by linarith
  have hk1 : 1 ≤ (kf p ℓ : ℝ) := by
    unfold kf; push_cast
    have := Nat.cast_nonneg (α := ℝ) ⌈4 * Real.log (10 * Kup p ℓ * ℓ)⌉₊
    linarith
  exact ⟨hℓ, hu, hL0, hL1, hk1, h2, h3.1, h3.2, Jf_ge p hε1 ℓ (by linarith) hLpos, h4⟩

theorem nfb_Lam21 (p : Par) (hε1 : p.ε0 ≤ 1 / 10) (ℓ : ℝ) (B : NfbB p ℓ) :
    Lam p ℓ ≤ 2.1 * Real.log ℓ := by
  have := B.hΛ1
  nlinarith [mul_le_mul_of_nonneg_right hε1 (by linarith [B.hu] : (0 : ℝ) ≤ Real.log ℓ)]

theorem nfb_Pfacts (ℓ : ℝ) (hℓ : 0 < ℓ) (hu : 1 ≤ Real.log ℓ) :
    Real.log ℓ ≤ (ℓ ^ (0.6 : ℝ) + (Real.log ℓ) ^ 2 + 1) * Real.log ℓ ∧
    (Real.log ℓ) ^ 2 ≤ (ℓ ^ (0.6 : ℝ) + (Real.log ℓ) ^ 2 + 1) * Real.log ℓ ∧
    ℓ ^ (0.6 : ℝ) * Real.log ℓ ≤ (ℓ ^ (0.6 : ℝ) + (Real.log ℓ) ^ 2 + 1) * Real.log ℓ := by
  have hr : 0 ≤ ℓ ^ (0.6 : ℝ) := Real.rpow_nonneg hℓ.le _
  set u := Real.log ℓ
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [mul_nonneg hr (by linarith : (0 : ℝ) ≤ u), sq_nonneg u,
    mul_nonneg (sq_nonneg u) (by linarith : (0 : ℝ) ≤ u)]

theorem nfb_wS (ℓ Λ u S ε : ℝ) (hΛ0 : 0 < Λ) (hΛ : Λ ≤ 2.1 * u) (hS : 0 ≤ S)
    (h : 2.1 * u * S ≤ ε * ℓ) : S ≤ ε * (ℓ / Λ) := by
  rw [← mul_div_assoc, le_div_iff₀ hΛ0]
  calc S * Λ ≤ S * (2.1 * u) := by gcongr
    _ = 2.1 * u * S := by ring
    _ ≤ ε * ℓ := h

theorem nfb_hf_facts (p : Par) (hε1 : p.ε0 ≤ 1 / 10) (ℓ : ℝ) (B : NfbB p ℓ) :
    0 < hf p ℓ ∧ hf p ℓ ≤ 1 := by
  have hΛ : 0 < Lam p ℓ := by linarith [B.hΛ0, B.hu]
  refine ⟨Real.exp_pos _, ?_⟩
  unfold hf
  rw [Real.exp_le_one_iff, neg_nonpos]
  apply div_nonneg (mul_nonneg (by linarith) (by linarith [B.hℓ])) hΛ.le

theorem nfb_Tfacts (p : Par) (hε1 : p.ε0 ≤ 1 / 10) (ℓ : ℝ) (B : NfbB p ℓ) :
    1 ≤ Tf p ℓ ∧ Tf p ℓ ≤ 28 * ℓ ^ 2 / hf p ℓ := by
  obtain ⟨h0, h1⟩ := nfb_hf_facts p hε1 ℓ B
  exact nfb_T_abs (Jf p ℓ) (hf p ℓ) ℓ B.hJ4 B.hJ2 h0 h1

theorem nfb_a_nonneg (p : Par) (hε1 : p.ε0 ≤ 1 / 10) (ℓ : ℝ) (B : NfbB p ℓ) :
    0 ≤ (1 - 3 * p.ε0) * ℓ / Lam p ℓ := by
  have hΛ : 0 < Lam p ℓ := by linarith [B.hΛ0, B.hu]
  exact div_nonneg (mul_nonneg (by linarith) (by linarith [B.hℓ])) hΛ.le

/-- `hM3` -/
theorem nf_hM3 (p : Par) (hε0 : 0 < p.ε0) (hε1 : p.ε0 ≤ 1 / 10) (hA0 : 1 ≤ p.A0)
    (hC1 : 1 ≤ p.C1) (hU0 : 0 ≤ p.U0) :
    ∀ᶠ ℓ : ℝ in Filter.atTop, 8 * Real.pi * Lam p ℓ ≤ ℓ := by
  filter_upwards [nfb_B p hε0 hε1 hA0 hC1 hU0, nfb_master 100] with ℓ B hm
  obtain ⟨hP1, hP2, hP3⟩ := nfb_Pfacts ℓ (by linarith [B.hℓ]) B.hu
  have hΛ := nfb_Lam21 p hε1 ℓ B
  have hpi := Real.pi_lt_d2
  have hu := B.hu
  nlinarith [mul_le_mul_of_nonneg_left hΛ (by positivity : (0 : ℝ) ≤ 8 * Real.pi)]

/-- `hM4` -/
theorem nf_hM4 (p : Par) (hε0 : 0 < p.ε0) (hε1 : p.ε0 ≤ 1 / 10) (hA0 : 1 ≤ p.A0)
    (hC1 : 1 ≤ p.C1) (hU0 : 0 ≤ p.U0) :
    ∀ᶠ ℓ : ℝ in Filter.atTop, (ℓ + 1 / 2) * Lam p ℓ ≤ 2 * ℓ * (Lam p ℓ - Real.log 2) ∧
      Real.log 2 < Lam p ℓ := by
  filter_upwards [nfb_B p hε0 hε1 hA0 hC1 hU0] with ℓ B
  have hl2 := Real.log_two_lt_d9
  have hΛ : 2 ≤ Lam p ℓ := by linarith [B.hΛ0, B.hu]
  have hℓ := B.hℓ
  refine ⟨?_, by linarith⟩
  nlinarith [mul_le_mul_of_nonneg_right hΛ (by linarith : (0 : ℝ) ≤ ℓ - 1 / 2)]

/-- `hM1` and `hM2`: lower bound for `ℓ/Λ - k/2`. -/
theorem nfb_Mlow (p : Par) (hε0 : 0 < p.ε0) (hε1 : p.ε0 ≤ 1 / 10) (hA0 : 1 ≤ p.A0)
    (hC1 : 1 ≤ p.C1) (hU0 : 0 ≤ p.U0) (Bd : ℝ) :
    ∀ᶠ ℓ : ℝ in Filter.atTop,
      max (kf p ℓ : ℝ) Bd ≤ ℓ / Lam p ℓ - (kf p ℓ : ℝ) / 2 := by
  filter_upwards [nfb_B p hε0 hε1 hA0 hC1 hU0, nfb_master (16 + 3 * |Bd|)] with ℓ B hm
  obtain ⟨hP1, hP2, hP3⟩ := nfb_Pfacts ℓ (by linarith [B.hℓ]) B.hu
  have hΛ := nfb_Lam21 p hε1 ℓ B
  have hΛ0 : 0 < Lam p ℓ := by linarith [B.hΛ0, B.hu]
  have hu := B.hu
  have hS := nfb_wS ℓ (Lam p ℓ) (Real.log ℓ) (7.5 * Real.log ℓ + |Bd|) 1 hΛ0 hΛ
    (by positivity) (by
      have := mul_le_mul_of_nonneg_left hP1 (abs_nonneg Bd)
      nlinarith [abs_nonneg Bd])
  have hk2 := B.hk2
  have hk1 := B.hk1
  apply max_le
  · linarith [le_abs_self Bd, abs_nonneg Bd]
  · linarith [le_abs_self Bd, abs_nonneg Bd]

theorem nf_hM1 (p : Par) (hε0 : 0 < p.ε0) (hε1 : p.ε0 ≤ 1 / 10) (hA0 : 1 ≤ p.A0)
    (hC1 : 1 ≤ p.C1) (hU0 : 0 ≤ p.U0) :
    ∀ᶠ ℓ : ℝ in Filter.atTop,
      max (kf p ℓ : ℝ) p.M0 ≤ ℓ / Lam p ℓ - (kf p ℓ : ℝ) / 2 :=
  nfb_Mlow p hε0 hε1 hA0 hC1 hU0 p.M0

theorem nf_hM2 (p : Par) (hε0 : 0 < p.ε0) (hε1 : p.ε0 ≤ 1 / 10) (hA0 : 1 ≤ p.A0)
    (hC1 : 1 ≤ p.C1) (hU0 : 0 ≤ p.U0) :
    ∀ᶠ ℓ : ℝ in Filter.atTop,
      p.C4 * (ℓ / Lam p ℓ - (kf p ℓ : ℝ) / 2) ^ (-(1 / 8 : ℝ)) ≤ 1 / 10 := by
  filter_upwards [nfb_Mlow p hε0 hε1 hA0 hC1 hU0 ((10 * |p.C4| + 1) ^ 8)] with ℓ h
  exact nfb_M2_abs p.C4 _ ((le_max_right _ _).trans h)

/-- `hb0` -/
theorem nf_hb0 (p : Par) (hε0 : 0 < p.ε0) (hε1 : p.ε0 ≤ 1 / 10) (hA0 : 1 ≤ p.A0)
    (hC1 : 1 ≤ p.C1) (hU0 : 0 ≤ p.U0) :
    ∀ᶠ ℓ : ℝ in Filter.atTop, 2 ≤ ℓ / Lam p ℓ - (kf p ℓ : ℝ) := by
  filter_upwards [nfb_B p hε0 hε1 hA0 hC1 hU0, nfb_master 15] with ℓ B hm
  obtain ⟨hP1, hP2, hP3⟩ := nfb_Pfacts ℓ (by linarith [B.hℓ]) B.hu
  have hΛ := nfb_Lam21 p hε1 ℓ B
  have hΛ0 : 0 < Lam p ℓ := by linarith [B.hΛ0, B.hu]
  have hu := B.hu
  have hS := nfb_wS ℓ (Lam p ℓ) (Real.log ℓ) (5 * Real.log ℓ + 2) 1 hΛ0 hΛ
    (by positivity) (by nlinarith)
  have hk2 := B.hk2
  linarith

/-- `hint` -/
theorem nf_hint (p : Par) (hε0 : 0 < p.ε0) (hε1 : p.ε0 ≤ 1 / 10) (hA0 : 1 ≤ p.A0)
    (hC1 : 1 ≤ p.C1) (hU0 : 0 ≤ p.U0) :
    ∀ᶠ ℓ : ℝ in Filter.atTop,
      Real.log 2 + (1 / 2 - 3 * p.ε0) * ℓ / Real.log ℓ ≤ (1 - 3 * p.ε0) * ℓ / Lam p ℓ := by
  filter_upwards [nfb_B p hε0 hε1 hA0 hC1 hU0, nfb_master (1 / p.ε0)] with ℓ B hm
  obtain ⟨hP1, hP2, hP3⟩ := nfb_Pfacts ℓ (by linarith [B.hℓ]) B.hu
  have hu := B.hu
  have hu0 : 0 < Real.log ℓ := by linarith
  have hΛ0 : 0 < Lam p ℓ := by linarith [B.hΛ0, B.hu]
  have hΛ1 := B.hΛ1
  have hℓ0 : 0 < ℓ := by linarith [B.hℓ]
  set ε := p.ε0 with hε
  set u := Real.log ℓ with hu_def
  set t := ℓ / u with ht
  have ht0 : 0 ≤ t := by positivity
  -- ε t ≥ 1
  have hεℓ : u ≤ ε * ℓ := by
    have : ε * ((1 / ε) * ((ℓ ^ (0.6 : ℝ) + u ^ 2 + 1) * u)) =
        (ℓ ^ (0.6 : ℝ) + u ^ 2 + 1) * u := by field_simp
    have h2 := mul_le_mul_of_nonneg_left hm hε0.le
    linarith
  have hεt : 1 ≤ ε * t := by
    rw [ht, ← mul_div_assoc, le_div_iff₀ hu0]; linarith
  have hbr : ε ≤ (1 - 3 * ε) / (2 + ε) - (1 / 2 - 3 * ε) := by
    rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg hε0.le hε0.le]
  have hl2 := Real.log_two_lt_d9
  have h1 : (1 - 3 * ε) * ℓ / ((2 + ε) * u) ≤ (1 - 3 * ε) * ℓ / Lam p ℓ :=
    div_le_div_of_nonneg_left (by apply mul_nonneg <;> linarith) hΛ0 hΛ1
  have h2 : (1 - 3 * ε) * ℓ / ((2 + ε) * u) = (1 - 3 * ε) / (2 + ε) * t := by
    rw [ht]; field_simp
  have h3 : (1 / 2 - 3 * ε) * ℓ / u = (1 / 2 - 3 * ε) * t := by rw [ht]; ring
  rw [h3]
  refine le_trans ?_ (h2 ▸ h1)
  nlinarith [mul_le_mul_of_nonneg_right hbr ht0]

end CarmichaelShort.T11

namespace CarmichaelShort.T11

theorem nfb_L3 (p : Par) (hε0 : 0 < p.ε0) (hε1 : p.ε0 ≤ 1 / 10) (ℓ : ℝ) (B : NfbB p ℓ)
    (hm : 19 * ((ℓ ^ (0.6 : ℝ) + (Real.log ℓ) ^ 2 + 1) * Real.log ℓ) ≤ ℓ) :
    Real.log (3 * Df p ℓ * (1 + Tf p ℓ)) ≤ 2 * ℓ / Lam p ℓ := by
  obtain ⟨hP1, hP2, hP3⟩ := nfb_Pfacts ℓ (by linarith [B.hℓ]) B.hu
  have hΛ := nfb_Lam21 p hε1 ℓ B
  have hΛ0 : 0 < Lam p ℓ := by linarith [B.hΛ0, B.hu]
  have hu := B.hu
  obtain ⟨hT1, hT2⟩ := nfb_Tfacts p hε1 ℓ B
  have hlog := (nfb_log_abs (Tf p ℓ) (Df p ℓ) ℓ (lDf p ℓ) ((1 - 3 * p.ε0) * ℓ / Lam p ℓ)
    (hf p ℓ) hT1 hT2 rfl rfl (by linarith [B.hℓ])).1
  have hr : 0 ≤ ℓ ^ (0.6 : ℝ) := Real.rpow_nonneg (by linarith [B.hℓ]) _
  have hS := nfb_wS ℓ (Lam p ℓ) (Real.log ℓ) (6 + 2 * Real.log ℓ + ℓ ^ (0.6 : ℝ)) 1 hΛ0 hΛ
    (by positivity) (by nlinarith)
  have ha : (1 - 3 * p.ε0) * ℓ / Lam p ℓ ≤ ℓ / Lam p ℓ := by
    apply div_le_div_of_nonneg_right _ hΛ0.le
    nlinarith [mul_nonneg hε0.le (by linarith [B.hℓ] : (0:ℝ) ≤ ℓ)]
  have e : 2 * ℓ / Lam p ℓ = 2 * (ℓ / Lam p ℓ) := by ring
  have := B.hlD1
  rw [e]
  linarith

theorem nf_hcorr (p : Par) (hε0 : 0 < p.ε0) (hε1 : p.ε0 ≤ 1 / 10) (hA0 : 1 ≤ p.A0)
    (hC1 : 1 ≤ p.C1) (hU0 : 0 ≤ p.U0) :
    ∀ᶠ ℓ : ℝ in Filter.atTop,
      10 ^ 4 * p.C1 * (Real.sqrt (Xf p ℓ) * (Lam p ℓ) ^ 2 *
        Real.log (3 * Df p ℓ * (1 + Tf p ℓ))) ≤ p.ε0 ^ 2 * (Xf p ℓ / (Lam p ℓ) ^ p.A0) := by
  filter_upwards [nfb_B p hε0 hε1 hA0 hC1 hU0, nfb_master 19,
    Real.tendsto_log_atTop.eventually_ge_atTop (2 * 10 ^ 4 * p.C1 * (3 : ℝ) ^ (p.A0 + 1) / p.ε0 ^ 2)]
    with ℓ B hm hK
  have hΛ := nfb_Lam21 p hε1 ℓ B
  have hΛ0 : 0 < Lam p ℓ := by linarith [B.hΛ0, B.hu]
  have hL3 := nfb_L3 p hε0 hε1 ℓ B hm
  exact nfb_corr_abs p.C1 p.A0 p.ε0 ℓ (Real.log ℓ) (Lam p ℓ) _ hε0 hC1 hA0 B.hu hΛ0
    (by linarith [B.hu]) hL3 (by linarith [B.hℓ]) hK

theorem nf_hM5 (p : Par) (hε0 : 0 < p.ε0) (hε1 : p.ε0 ≤ 1 / 10) (hA0 : 1 ≤ p.A0)
    (hC1 : 1 ≤ p.C1) (hU0 : 0 ≤ p.U0) :
    ∀ᶠ ℓ : ℝ in Filter.atTop, 4 * Tf p ℓ * Df p ℓ * ℓ ≤
      Real.exp ((1 - 2 * p.ε0) * (ℓ / Lam p ℓ - (kf p ℓ : ℝ) / 2)) := by
  filter_upwards [nfb_B p hε0 hε1 hA0 hC1 hU0, nfb_master (27 / p.ε0)] with ℓ B hm
  obtain ⟨hP1, hP2, hP3⟩ := nfb_Pfacts ℓ (by linarith [B.hℓ]) B.hu
  have hΛ := nfb_Lam21 p hε1 ℓ B
  have hΛ0 : 0 < Lam p ℓ := by linarith [B.hΛ0, B.hu]
  have hu := B.hu
  have hℓ0 : 0 < ℓ := by linarith [B.hℓ]
  obtain ⟨hT1, hT2⟩ := nfb_Tfacts p hε1 ℓ B
  have hlog := (nfb_log_abs (Tf p ℓ) (Df p ℓ) ℓ (lDf p ℓ) ((1 - 3 * p.ε0) * ℓ / Lam p ℓ)
    (hf p ℓ) hT1 hT2 rfl rfl hℓ0).2
  have hDpos : 0 < Df p ℓ := Real.exp_pos _
  have hpos : 0 < 4 * Tf p ℓ * Df p ℓ * ℓ := by
    have : 0 < Tf p ℓ := by linarith
    positivity
  rw [← Real.log_le_iff_le_exp hpos]
  have hr : 0 ≤ ℓ ^ (0.6 : ℝ) := Real.rpow_nonneg hℓ0.le _
  have hεm : p.ε0 * ((27 / p.ε0) * ((ℓ ^ (0.6 : ℝ) + (Real.log ℓ) ^ 2 + 1) * Real.log ℓ)) =
      27 * ((ℓ ^ (0.6 : ℝ) + (Real.log ℓ) ^ 2 + 1) * Real.log ℓ) := by field_simp
  have hεm2 := mul_le_mul_of_nonneg_left hm hε0.le
  have hS := nfb_wS ℓ (Lam p ℓ) (Real.log ℓ) (6 + 3 * Real.log ℓ + ℓ ^ (0.6 : ℝ) +
    2.5 * Real.log ℓ) p.ε0 hΛ0 hΛ (by positivity) (by nlinarith)
  have ha : (1 - 3 * p.ε0) * ℓ / Lam p ℓ = (1 - 3 * p.ε0) * (ℓ / Lam p ℓ) := by ring
  rw [ha] at hlog
  have hk2 := B.hk2
  have hk1 := B.hk1
  have hlD := B.hlD1
  nlinarith [mul_nonneg hε0.le (by linarith : (0 : ℝ) ≤ (kf p ℓ : ℝ))]

theorem nf_hfin (p : Par) (hε0 : 0 < p.ε0) (hε1 : p.ε0 ≤ 1 / 10) (hA0 : 1 ≤ p.A0)
    (hC1 : 1 ≤ p.C1) (hU0 : 0 ≤ p.U0) :
    ∀ᶠ ℓ : ℝ in Filter.atTop, (1 / 2 - p.ε0) * ℓ + Real.log (4 * Df p ℓ * ℓ) +
      (1 - 3 * p.ε0) * ℓ / Lam p ℓ ≤ (ℓ / Lam p ℓ - (kf p ℓ : ℝ)) * Real.log ℓ := by
  filter_upwards [nfb_B p hε0 hε1 hA0 hC1 hU0, nfb_master (21 / p.ε0),
    Real.tendsto_log_atTop.eventually_ge_atTop (4 / p.ε0)] with ℓ B hm hu4
  obtain ⟨hP1, hP2, hP3⟩ := nfb_Pfacts ℓ (by linarith [B.hℓ]) B.hu
  have hΛ0 : 0 < Lam p ℓ := by linarith [B.hΛ0, B.hu]
  have hu := B.hu
  have hℓ0 : 0 < ℓ := by linarith [B.hℓ]
  have hΛ1 := B.hΛ1
  have hΛ2 := B.hΛ0
  have hr : 0 ≤ ℓ ^ (0.6 : ℝ) := Real.rpow_nonneg hℓ0.le _
  have hεu : 4 ≤ p.ε0 * Real.log ℓ := by
    rw [div_le_iff₀ hε0] at hu4; linarith
  -- log(4 D ℓ)
  have hDpos : 0 < Df p ℓ := Real.exp_pos _
  have hlog : Real.log (4 * Df p ℓ * ℓ) ≤ 6 + lDf p ℓ + Real.log ℓ := by
    rw [Real.log_mul (by positivity) hℓ0.ne', Real.log_mul (by norm_num) hDpos.ne']
    have : Real.log (Df p ℓ) = lDf p ℓ := Real.log_exp _
    have h4 := nfb_log_le_six 4 (by norm_num) (by norm_num)
    linarith
  set w := ℓ / Lam p ℓ with hw
  set ε := p.ε0 with hε
  set u := Real.log ℓ with hu_def
  have hw0 : 0 ≤ w := by positivity
  have hwΛ : w * Lam p ℓ = ℓ := div_mul_cancel₀ ℓ hΛ0.ne'
  have hwu : ℓ / (2 + ε) ≤ w * u := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hΛ1 hw0]
  have hl : (1 / 2 - ε / 4) * ℓ ≤ ℓ / (2 + ε) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg ε) hℓ0.le]
  have hwsmall : w ≤ ε * ℓ / 8 := by
    rw [hw, div_le_iff₀ hΛ0]
    nlinarith [mul_le_mul_of_nonneg_left hΛ2 (by positivity : (0 : ℝ) ≤ ε * ℓ / 8),
      mul_le_mul_of_nonneg_left hεu hℓ0.le]
  have h13 : (1 - 3 * ε) * ℓ / Lam p ℓ ≤ w := by
    have : (1 - 3 * ε) * ℓ / Lam p ℓ = (1 - 3 * ε) * w := by rw [hw]; ring
    rw [this]; nlinarith
  have hku : (kf p ℓ : ℝ) * u ≤ 5 * u ^ 2 := by nlinarith [B.hk2]
  have hεℓ : 21 * ((ℓ ^ (0.6 : ℝ) + u ^ 2 + 1) * u) ≤ ε * ℓ := by
    have : ε * ((21 / ε) * ((ℓ ^ (0.6 : ℝ) + u ^ 2 + 1) * u)) =
        21 * ((ℓ ^ (0.6 : ℝ) + u ^ 2 + 1) * u) := by field_simp
    have h2 := mul_le_mul_of_nonneg_left hm hε0.le
    linarith
  have hlD := B.hlD1
  have hexp : (ℓ / Lam p ℓ - (kf p ℓ : ℝ)) * u = w * u - (kf p ℓ : ℝ) * u := by rw [hw]; ring
  rw [hexp]
  nlinarith

end CarmichaelShort.T11


namespace CarmichaelShort.T11
open Filter

theorem nfc_E (c a : ℝ) : ∀ᶠ ℓ : ℝ in atTop, c * (Real.log ℓ) ^ a ≤ ℓ := by
  have h := (isLittleO_log_rpow_rpow_atTop a (zero_lt_one : (0 : ℝ) < 1)).bound
    (c := 1 / (|c| + 1)) (by positivity)
  filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with ℓ hℓ hl1
  have hl : 0 ≤ Real.log ℓ := Real.log_nonneg hl1.le
  have h0 : 0 ≤ ℓ := by linarith
  have hp : 0 ≤ Real.log ℓ ^ a := Real.rpow_nonneg hl _
  rw [Real.norm_eq_abs, abs_of_nonneg hp, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg h0 _), Real.rpow_one] at hℓ
  have hA1 : 0 < |c| + 1 := by positivity
  calc c * Real.log ℓ ^ a ≤ |c| * Real.log ℓ ^ a :=
        mul_le_mul_of_nonneg_right (le_abs_self c) hp
    _ ≤ (|c| + 1) * Real.log ℓ ^ a := by nlinarith
    _ ≤ (|c| + 1) * (1 / (|c| + 1) * ℓ) := mul_le_mul_of_nonneg_left hℓ hA1.le
    _ = ℓ := by field_simp

theorem nfc_ctx (p : Par) (hε0 : 0 < p.ε0) (hε1 : p.ε0 ≤ 1 / 10) (hA0 : 1 ≤ p.A0)
    (hC1 : 1 ≤ p.C1) (hU0 : 0 ≤ p.U0) :
    ∀ᶠ ℓ : ℝ in atTop, 1 ≤ ℓ ∧ 1 ≤ Real.log ℓ ∧ 2 * Real.log ℓ ≤ Lam p ℓ ∧
      Lam p ℓ ≤ 3 * Real.log ℓ ∧ (kf p ℓ : ℝ) ≤ 5 * Real.log ℓ ∧ ℓ ^ 2 ≤ Xf p ℓ := by
  filter_upwards [basic1 p hε0 hε1 hA0 hC1 hU0, basic2 p hε0 hε1 hA0 hC1 hU0,
    eventually_ge_atTop (1 : ℝ)] with ℓ h1 h2 hl
  obtain ⟨hu, -, -, -, hL1, hL2⟩ := h1
  refine ⟨hl, hu, hL1, by nlinarith [mul_nonneg (sub_nonneg.2 hε1) (by linarith : (0:ℝ) ≤ Real.log ℓ)], h2, ?_⟩
  unfold Xf
  have : (1 : ℝ) ≤ Real.log ℓ ^ (2 * p.A0 + 10) := Real.one_le_rpow hu (by linarith)
  nlinarith [sq_nonneg ℓ]

theorem nfc_lam_rpow (Λ u a : ℝ) (ha : 0 ≤ a) (h0 : 0 ≤ Λ) (h : Λ ≤ 3 * u) (hu : 0 ≤ u) :
    Λ ^ a ≤ 3 ^ a * u ^ a := by
  calc Λ ^ a ≤ (3 * u) ^ a := Real.rpow_le_rpow h0 h ha
    _ = 3 ^ a * u ^ a := Real.mul_rpow (by norm_num) hu

theorem nf_hN1 (p : Par) (hε0 : 0 < p.ε0) (hε1 : p.ε0 ≤ 1 / 10) (hA0 : 1 ≤ p.A0)
    (hC1 : 1 ≤ p.C1) (hU0 : 0 ≤ p.U0) :
    ∀ᶠ ℓ : ℝ in atTop, 2 * (kf p ℓ : ℝ) * (Lam p ℓ) ^ p.A0 ≤ Xf p ℓ := by
  filter_upwards [nfc_ctx p hε0 hε1 hA0 hC1 hU0,
    nfc_E (10 * 3 ^ p.A0) (p.A0 + 1)] with ℓ hc hE
  obtain ⟨hl, hu, hL1, hL2, hk, hX⟩ := hc
  have hu0 : 0 < Real.log ℓ := by linarith
  have hΛ := nfc_lam_rpow (Lam p ℓ) (Real.log ℓ) p.A0 (by linarith) (by linarith) hL2 hu0.le
  have hpow : Real.log ℓ ^ (p.A0 + 1) = Real.log ℓ ^ p.A0 * Real.log ℓ := by
    rw [Real.rpow_add hu0, Real.rpow_one]
  have h3 : (0 : ℝ) ≤ 3 ^ p.A0 := by positivity
  have hup : (0 : ℝ) ≤ Real.log ℓ ^ p.A0 := Real.rpow_nonneg hu0.le _
  have hk0 : (0 : ℝ) ≤ (kf p ℓ : ℝ) := Nat.cast_nonneg _
  have hΛ0 : (0 : ℝ) ≤ (Lam p ℓ) ^ p.A0 := Real.rpow_nonneg (by linarith) _
  calc 2 * (kf p ℓ : ℝ) * (Lam p ℓ) ^ p.A0 ≤ 2 * (5 * Real.log ℓ) * (3 ^ p.A0 * Real.log ℓ ^ p.A0) := by
        gcongr
    _ = 10 * 3 ^ p.A0 * Real.log ℓ ^ (p.A0 + 1) := by rw [hpow]; ring
    _ ≤ ℓ := hE
    _ ≤ ℓ ^ 2 := by nlinarith
    _ ≤ Xf p ℓ := hX

theorem nf_hN6 (p : Par) (hε0 : 0 < p.ε0) (hε1 : p.ε0 ≤ 1 / 10) (hA0 : 1 ≤ p.A0)
    (hC1 : 1 ≤ p.C1) (hU0 : 0 ≤ p.U0) :
    ∀ᶠ ℓ : ℝ in atTop, 5 * (kf p ℓ : ℝ) ≤ p.ε0 * (Xf p ℓ / (2 * (Lam p ℓ) ^ p.A0)) := by
  filter_upwards [nfc_ctx p hε0 hε1 hA0 hC1 hU0,
    nfc_E (50 * 3 ^ p.A0 / p.ε0) (p.A0 + 1)] with ℓ hc hE
  obtain ⟨hl, hu, hL1, hL2, hk, hX⟩ := hc
  have hu0 : 0 < Real.log ℓ := by linarith
  have hΛ := nfc_lam_rpow (Lam p ℓ) (Real.log ℓ) p.A0 (by linarith) (by linarith) hL2 hu0.le
  have hpow : Real.log ℓ ^ (p.A0 + 1) = Real.log ℓ ^ p.A0 * Real.log ℓ := by
    rw [Real.rpow_add hu0, Real.rpow_one]
  have h3 : (0 : ℝ) ≤ 3 ^ p.A0 := by positivity
  have hup : (0 : ℝ) ≤ Real.log ℓ ^ p.A0 := Real.rpow_nonneg hu0.le _
  have hΛpos : 0 < (Lam p ℓ) ^ p.A0 := Real.rpow_pos_of_pos (by linarith) _
  have hk0 : (0 : ℝ) ≤ (kf p ℓ : ℝ) := Nat.cast_nonneg _
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  have hE' : 50 * 3 ^ p.A0 * Real.log ℓ ^ (p.A0 + 1) ≤ p.ε0 * ℓ := by
    have := mul_le_mul_of_nonneg_left hE hε0.le
    have e : p.ε0 * (50 * 3 ^ p.A0 / p.ε0 * Real.log ℓ ^ (p.A0 + 1)) =
        50 * 3 ^ p.A0 * Real.log ℓ ^ (p.A0 + 1) := by field_simp
    linarith
  calc 5 * (kf p ℓ : ℝ) * (2 * (Lam p ℓ) ^ p.A0)
      ≤ 5 * (5 * Real.log ℓ) * (2 * (3 ^ p.A0 * Real.log ℓ ^ p.A0)) := by gcongr
    _ = 50 * 3 ^ p.A0 * Real.log ℓ ^ (p.A0 + 1) := by rw [hpow]; ring
    _ ≤ p.ε0 * ℓ := hE'
    _ ≤ p.ε0 * ℓ ^ 2 := by gcongr; nlinarith
    _ ≤ p.ε0 * Xf p ℓ := by gcongr

theorem nf_hN2 (p : Par) (hε0 : 0 < p.ε0) (hε1 : p.ε0 ≤ 1 / 10) (hA0 : 1 ≤ p.A0)
    (hC1 : 1 ≤ p.C1) (hU0 : 0 ≤ p.U0) :
    ∀ᶠ ℓ : ℝ in atTop, 16 * ℓ * (Lam p ℓ) ^ (p.A0 - 1) ≤ p.ε0 * Xf p ℓ := by
  filter_upwards [nfc_ctx p hε0 hε1 hA0 hC1 hU0,
    nfc_E (16 * 3 ^ (p.A0 - 1) / p.ε0) (p.A0 - 1)] with ℓ hc hE
  obtain ⟨hl, hu, hL1, hL2, hk, hX⟩ := hc
  have hu0 : 0 < Real.log ℓ := by linarith
  have hΛ := nfc_lam_rpow (Lam p ℓ) (Real.log ℓ) (p.A0 - 1) (by linarith) (by linarith) hL2 hu0.le
  have hE' : 16 * 3 ^ (p.A0 - 1) * Real.log ℓ ^ (p.A0 - 1) ≤ p.ε0 * ℓ := by
    have := mul_le_mul_of_nonneg_left hE hε0.le
    have e : p.ε0 * (16 * 3 ^ (p.A0 - 1) / p.ε0 * Real.log ℓ ^ (p.A0 - 1)) =
        16 * 3 ^ (p.A0 - 1) * Real.log ℓ ^ (p.A0 - 1) := by field_simp
    linarith
  have h16 : 16 * (Lam p ℓ) ^ (p.A0 - 1) ≤ p.ε0 * ℓ := by linarith
  calc 16 * ℓ * (Lam p ℓ) ^ (p.A0 - 1) = ℓ * (16 * (Lam p ℓ) ^ (p.A0 - 1)) := by ring
    _ ≤ ℓ * (p.ε0 * ℓ) := by gcongr
    _ = p.ε0 * ℓ ^ 2 := by ring
    _ ≤ p.ε0 * Xf p ℓ := by gcongr

theorem nf_hN3 (p : Par) (hε0 : 0 < p.ε0) (hε1 : p.ε0 ≤ 1 / 10) (hA0 : 1 ≤ p.A0)
    (hC1 : 1 ≤ p.C1) (hU0 : 0 ≤ p.U0) :
    ∀ᶠ ℓ : ℝ in atTop, 4 * ℓ ^ 2 * (Lam p ℓ) ^ (p.A0 - 1) ≤ Xf p ℓ := by
  filter_upwards [nfc_ctx p hε0 hε1 hA0 hC1 hU0,
    Real.tendsto_log_atTop.eventually_ge_atTop (4 * 3 ^ (p.A0 - 1))] with ℓ hc hu4
  obtain ⟨hl, hu, hL1, hL2, hk, hX⟩ := hc
  have hu0 : 0 < Real.log ℓ := by linarith
  have hΛ := nfc_lam_rpow (Lam p ℓ) (Real.log ℓ) (p.A0 - 1) (by linarith) (by linarith) hL2 hu0.le
  have hB : Real.log ℓ ^ (2 * p.A0 + 10) = Real.log ℓ ^ (p.A0 - 1) * Real.log ℓ ^ (p.A0 + 11) := by
    rw [← Real.rpow_add hu0]; congr 1; ring
  have hge : Real.log ℓ ≤ Real.log ℓ ^ (p.A0 + 11) := by
    calc Real.log ℓ = Real.log ℓ ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hu (by linarith)
  have hup : (0 : ℝ) ≤ Real.log ℓ ^ (p.A0 - 1) := Real.rpow_nonneg hu0.le _
  have key : 4 * (Lam p ℓ) ^ (p.A0 - 1) ≤ Real.log ℓ ^ (2 * p.A0 + 10) := by
    rw [hB]
    calc 4 * (Lam p ℓ) ^ (p.A0 - 1) ≤ 4 * (3 ^ (p.A0 - 1) * Real.log ℓ ^ (p.A0 - 1)) := by gcongr
      _ = (4 * 3 ^ (p.A0 - 1)) * Real.log ℓ ^ (p.A0 - 1) := by ring
      _ ≤ Real.log ℓ * Real.log ℓ ^ (p.A0 - 1) := by gcongr
      _ ≤ Real.log ℓ ^ (p.A0 + 11) * Real.log ℓ ^ (p.A0 - 1) := by gcongr
      _ = _ := by ring
  unfold Xf
  calc 4 * ℓ ^ 2 * (Lam p ℓ) ^ (p.A0 - 1) = ℓ ^ 2 * (4 * (Lam p ℓ) ^ (p.A0 - 1)) := by ring
    _ ≤ ℓ ^ 2 * Real.log ℓ ^ (2 * p.A0 + 10) := by gcongr

theorem nf_hN4 (p : Par) (hε0 : 0 < p.ε0) (hε1 : p.ε0 ≤ 1 / 10) (hA0 : 1 ≤ p.A0)
    (hC1 : 1 ≤ p.C1) (hU0 : 0 ≤ p.U0) :
    ∀ᶠ ℓ : ℝ in atTop, 96 * (Lam p ℓ) ^ (p.A0 - 1) ≤ Real.sqrt (Xf p ℓ) := by
  filter_upwards [nfc_ctx p hε0 hε1 hA0 hC1 hU0,
    nfc_E (96 * 3 ^ (p.A0 - 1)) (p.A0 - 1)] with ℓ hc hE
  obtain ⟨hl, hu, hL1, hL2, hk, hX⟩ := hc
  have hu0 : 0 < Real.log ℓ := by linarith
  have hΛ := nfc_lam_rpow (Lam p ℓ) (Real.log ℓ) (p.A0 - 1) (by linarith) (by linarith) hL2 hu0.le
  have hs : ℓ ≤ Real.sqrt (Xf p ℓ) := by
    rw [Real.le_sqrt' (by linarith)]; exact hX
  calc 96 * (Lam p ℓ) ^ (p.A0 - 1) ≤ 96 * (3 ^ (p.A0 - 1) * Real.log ℓ ^ (p.A0 - 1)) := by gcongr
    _ = 96 * 3 ^ (p.A0 - 1) * Real.log ℓ ^ (p.A0 - 1) := by ring
    _ ≤ ℓ := hE
    _ ≤ _ := hs

theorem nf_hN5 (p : Par) (hε0 : 0 < p.ε0) (hε1 : p.ε0 ≤ 1 / 10) (hA0 : 1 ≤ p.A0)
    (hC1 : 1 ≤ p.C1) (hU0 : 0 ≤ p.U0) :
    ∀ᶠ ℓ : ℝ in atTop, Real.log (200 * ℓ) ≤
      1 / (2 * (384 * Real.pi) ^ 2) * (ℓ / Lam p ℓ - (kf p ℓ : ℝ) / 2) /
        (25 * (2 * (Lam p ℓ) ^ p.A0) ^ 2) := by
  have hc3 : 0 < 1 / (2 * (384 * Real.pi) ^ 2) := by positivity
  obtain ⟨c3, hc3d⟩ : ∃ c3 : ℝ, c3 = 1 / (2 * (384 * Real.pi) ^ 2) := ⟨_, rfl⟩
  rw [← hc3d] at hc3 ⊢
  filter_upwards [nfc_ctx p hε0 hε1 hA0 hC1 hU0,
    nfc_E 15 2, nfc_E (1200 * (3 ^ p.A0) ^ 2 / c3) (2 * p.A0 + 2),
    Real.tendsto_log_atTop.eventually_ge_atTop (Real.log 200)] with ℓ hc hE1 hE2 hu200
  obtain ⟨hl, hu, hL1, hL2, hk, hX⟩ := hc
  have hu0 : 0 < Real.log ℓ := by linarith
  have hΛpos : 0 < Lam p ℓ := by linarith
  have hΛ := nfc_lam_rpow (Lam p ℓ) (Real.log ℓ) p.A0 (by linarith) hΛpos.le hL2 hu0.le
  have hu2 : Real.log ℓ ^ (2 : ℝ) = Real.log ℓ ^ 2 := Real.rpow_two _
  rw [hu2] at hE1
  -- lower bound for t
  have ht : ℓ / (6 * Real.log ℓ) ≤ ℓ / Lam p ℓ - (kf p ℓ : ℝ) / 2 := by
    have h1 : ℓ / (3 * Real.log ℓ) ≤ ℓ / Lam p ℓ :=
      div_le_div_of_nonneg_left (by linarith) hΛpos hL2
    have h2 : 5 * Real.log ℓ / 2 ≤ ℓ / (6 * Real.log ℓ) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have h3 : ℓ / (3 * Real.log ℓ) = ℓ / (6 * Real.log ℓ) + ℓ / (6 * Real.log ℓ) := by
      field_simp; ring
    linarith
  have hW : (0 : ℝ) ≤ 3 ^ p.A0 * Real.log ℓ ^ p.A0 := by positivity
  have hΛA : 0 < (Lam p ℓ) ^ p.A0 := Real.rpow_pos_of_pos hΛpos _
  rw [le_div_iff₀ (by positivity)]
  have hlog : Real.log (200 * ℓ) ≤ 2 * Real.log ℓ := by
    rw [Real.log_mul (by norm_num) (by linarith)]; linarith
  have hden : 25 * (2 * (Lam p ℓ) ^ p.A0) ^ 2 ≤ 100 * (3 ^ p.A0 * Real.log ℓ ^ p.A0) ^ 2 := by
    nlinarith [hΛ, hΛA]
  have hE2' : 1200 * (3 ^ p.A0) ^ 2 * Real.log ℓ ^ (2 * p.A0 + 2) ≤ c3 * ℓ := by
    have := mul_le_mul_of_nonneg_left hE2 hc3.le
    have e : c3 * (1200 * (3 ^ p.A0) ^ 2 / c3 * Real.log ℓ ^ (2 * p.A0 + 2)) =
        1200 * (3 ^ p.A0) ^ 2 * Real.log ℓ ^ (2 * p.A0 + 2) := by field_simp
    linarith
  have hpw : Real.log ℓ ^ (2 * p.A0 + 2) = (Real.log ℓ ^ p.A0) ^ 2 * Real.log ℓ ^ 2 := by
    have e1 : Real.log ℓ ^ (2 * p.A0) = (Real.log ℓ ^ p.A0) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; congr 1; push_cast; ring
    rw [Real.rpow_add hu0, e1, Real.rpow_two]
  rw [hpw] at hE2'
  calc Real.log (200 * ℓ) * (25 * (2 * (Lam p ℓ) ^ p.A0) ^ 2)
      ≤ (2 * Real.log ℓ) * (100 * (3 ^ p.A0 * Real.log ℓ ^ p.A0) ^ 2) := by
        gcongr
    _ ≤ c3 * (ℓ / (6 * Real.log ℓ)) := by
        rw [mul_div_assoc', le_div_iff₀ (by positivity)]
        have : (2 * Real.log ℓ) * (100 * (3 ^ p.A0 * Real.log ℓ ^ p.A0) ^ 2) * (6 * Real.log ℓ)
            = 1200 * (3 ^ p.A0) ^ 2 * ((Real.log ℓ ^ p.A0) ^ 2 * Real.log ℓ ^ 2) := by ring
        rw [this]; exact hE2'
    _ ≤ c3 * (ℓ / Lam p ℓ - (kf p ℓ : ℝ) / 2) := by gcongr

end CarmichaelShort.T11

namespace CarmichaelShort.T11

theorem num_facts (p : Par) (hε0 : 0 < p.ε0) (hε1 : p.ε0 ≤ 1 / 10) (hA0 : 1 ≤ p.A0)
    (hC1 : 1 ≤ p.C1) (hU0 : 0 ≤ p.U0) : ∀ᶠ ℓ : ℝ in Filter.atTop, NF p ℓ := by
  filter_upwards [nf_l1 p hε0 hε1 hA0 hC1 hU0, nf_hX p hε0 hε1 hA0 hC1 hU0,
    nf_hLam p hε0 hε1 hA0 hC1 hU0, nf_hk p hε0 hε1 hA0 hC1 hU0, nf_hcorr p hε0 hε1 hA0 hC1 hU0,
    nf_hk2 p hε0 hε1 hA0 hC1 hU0, nf_hD p hε0 hε1 hA0 hC1 hU0, nf_hM1 p hε0 hε1 hA0 hC1 hU0,
    nf_hM2 p hε0 hε1 hA0 hC1 hU0, nf_hM3 p hε0 hε1 hA0 hC1 hU0, nf_hM4 p hε0 hε1 hA0 hC1 hU0,
    nf_hM5 p hε0 hε1 hA0 hC1 hU0, nf_hb0 p hε0 hε1 hA0 hC1 hU0, nf_hfin p hε0 hε1 hA0 hC1 hU0,
    nf_hint p hε0 hε1 hA0 hC1 hU0, nf_hN1 p hε0 hε1 hA0 hC1 hU0, nf_hN2 p hε0 hε1 hA0 hC1 hU0,
    nf_hN3 p hε0 hε1 hA0 hC1 hU0, nf_hN4 p hε0 hε1 hA0 hC1 hU0, nf_hN5 p hε0 hε1 hA0 hC1 hU0,
    nf_hN6 p hε0 hε1 hA0 hC1 hU0] with ℓ a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17
    a18 a19 a20 a21
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20,
    a21⟩

end CarmichaelShort.T11

theorem solution (p : T11.Par) (hε0 : 0 < p.ε0) (hε1 : p.ε0 ≤ 1 / 10) (hA0 : 1 ≤ p.A0)
    (hC1 : 1 ≤ p.C1) (hU0 : 0 ≤ p.U0) : ∀ᶠ ℓ : ℝ in Filter.atTop, T11.NF p ℓ :=
  T11.num_facts p hε0 hε1 hA0 hC1 hU0
