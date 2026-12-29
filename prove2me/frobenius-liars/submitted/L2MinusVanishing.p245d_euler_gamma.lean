import Mathlib
import Definitions.Def_L2MinusVanishing

open L2MinusVanishing

namespace P245DKg

/-! ### Euler's constant -/

set_option maxRecDepth 100000 in
lemma H4096 : (harmonic 4096 : ℚ) < 889511 / 100000 := by decide +kernel

set_option maxRecDepth 100000 in
lemma H4095 : (88948 / 10000 : ℚ) < harmonic 4095 := by decide +kernel

lemma log4096 : Real.log 4096 = 12 * Real.log 2 := by
  rw [show (4096 : ℝ) = 2 ^ 12 by norm_num, Real.log_pow]; norm_num

lemma gamma_hi : Real.eulerMascheroniConstant < 57735 / 100000 := by
  have h := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 4096
  rw [Real.eulerMascheroniSeq'] at h
  rw [if_neg (by norm_num)] at h
  have hH : ((harmonic 4096 : ℚ) : ℝ) < 889511 / 100000 := by
    have h1 : ((harmonic 4096 : ℚ) : ℝ) < ((889511 / 100000 : ℚ) : ℝ) := Rat.cast_lt.2 H4096
    have h2 : ((889511 / 100000 : ℚ) : ℝ) = 889511 / 100000 := by norm_num
    linarith
  have := Real.log_two_gt_d9
  have e : Real.log ((4096 : ℕ) : ℝ) = 12 * Real.log 2 := by
    rw [← log4096]; norm_num
  rw [e] at h
  linarith

lemma gamma_lo : (57703 / 100000 : ℝ) < Real.eulerMascheroniConstant := by
  have h := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 4095
  rw [Real.eulerMascheroniSeq] at h
  have hH : (88948 / 10000 : ℝ) < ((harmonic 4095 : ℚ) : ℝ) := by
    have h1 : ((88948 / 10000 : ℚ) : ℝ) < ((harmonic 4095 : ℚ) : ℝ) := Rat.cast_lt.2 H4095
    have h2 : ((88948 / 10000 : ℚ) : ℝ) = 88948 / 10000 := by norm_num
    linarith
  have := Real.log_two_lt_d9
  have e : Real.log (((4095 : ℕ) : ℝ) + 1) = 12 * Real.log 2 := by
    rw [← log4096]; norm_num
  rw [e] at h
  linarith

end P245DKg

theorem solution : (57703 / 100000 : ℝ) < Real.eulerMascheroniConstant ∧
    Real.eulerMascheroniConstant < 57735 / 100000 :=
  ⟨P245DKg.gamma_lo, P245DKg.gamma_hi⟩
