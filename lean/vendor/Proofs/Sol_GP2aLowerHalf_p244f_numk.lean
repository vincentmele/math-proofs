/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.p244f_numk`, Prove2Me theorem 4af7963f-55c1-5508-bafe-3ae6a3510dc4
  https://prove2.me/theorems/4af7963f-55c1-5508-bafe-3ae6a3510dc4
Submission 35ee6a21-7baa-4a8c-a51f-953aee9f540d by vincentmele,
  submitted 2026-12-27 13:14 UTC, accepted 2026-12-27 13:17 UTC.
Statement by vincentmele, published 2026-12-27 13:00 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 13:17 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_p244f_numk`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf

namespace GP2aLowerHalf

private theorem p244f_numk_sqrt (m : ℕ) (hm : 1 ≤ m) :
    Real.sqrt (Real.pi / (6 * m)) ≤ 0.7237 / Real.sqrt m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hS : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm'
  have hmne : (m : ℝ) ≠ 0 := hm'.ne'
  have h1 : Real.pi / (6 * m) = (Real.pi / 6) / m := by field_simp
  rw [h1, Real.sqrt_div (by positivity), le_div_iff₀ hS]
  have h2 : Real.sqrt (Real.pi / 6) ≤ 0.7237 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    have := Real.pi_lt_d4
    nlinarith
  have hSne : Real.sqrt m ≠ 0 := hS.ne'
  calc Real.sqrt (Real.pi / 6) / Real.sqrt m * Real.sqrt m = Real.sqrt (Real.pi / 6) := by
        field_simp
    _ ≤ 0.7237 := h2

private theorem p244f_numk_bern (s n' m : ℕ) (hm : 1 ≤ m) (h4 : 4 * m ≤ n')
    (hρ : 4 * (s : ℝ) * m ≤ 0.18 * n') :
    (0.91 : ℝ) ≤ (1 - 2 * ((m : ℝ) / n')) ^ s := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h4' : 4 * (m : ℝ) ≤ n' := by exact_mod_cast h4
  have hn : (0 : ℝ) < n' := by linarith
  have hr : (m : ℝ) / n' ≤ 1 / 4 := by
    rw [div_le_iff₀ hn]; linarith
  have hr0 : 0 ≤ (m : ℝ) / n' := by positivity
  have hb := one_add_mul_le_pow (a := -2 * ((m : ℝ) / n')) (by linarith) s
  have h5 : (s : ℝ) * ((m : ℝ) / n') ≤ 0.18 / 4 := by
    rw [← mul_div_assoc, div_le_iff₀ hn]; linarith
  have h6 : 1 + (s : ℝ) * (-2 * ((m : ℝ) / n')) = 1 - 2 * ((s : ℝ) * ((m : ℝ) / n')) := by
    ring
  have h7 : 1 + -2 * ((m : ℝ) / n') = 1 - 2 * ((m : ℝ) / n') := by ring
  rw [h6, h7] at hb
  linarith

end GP2aLowerHalf

open GP2aLowerHalf

theorem _root_.P2MRelease.sol_GP2aLowerHalf_p244f_numk (κ s N n' m : ℕ) (K : ℝ) (hκ : 1 ≤ κ) (hm : 1 ≤ m) (hn' : n' + s = N)
    (h4 : 4 * m ≤ n') (hρ : 4 * (s : ℝ) * m ≤ 0.18 * n') (hK : 0 ≤ K)
    (hKb : ((κ : ℝ) + 1) * K * (0.71 : ℝ) ^ κ ≤ 1 / 100) :
    ((1 - 2 * ((m : ℝ) / n')) ^ (N - n'))⁻¹ *
      (3 / 2 * (0.71 : ℝ) ^ κ * K * Real.sqrt (Real.pi / (6 * m))) ≤
        1 / (40 * ((κ : ℝ) + 1) * Real.sqrt m) := by
  have hNn : N - n' = s := by omega
  rw [hNn]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hS : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm'
  have hk0 : (0 : ℝ) ≤ κ := by positivity
  have hB := p244f_numk_bern s n' m hm h4 hρ
  have hinv : ((1 - 2 * ((m : ℝ) / n')) ^ s)⁻¹ ≤ 1.1 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    have h11 : ((1.1 : ℝ))⁻¹ ≤ 0.91 := by norm_num
    exact h11.trans hB
  have hsq := p244f_numk_sqrt m hm
  have hc0 : 0 ≤ (0.71 : ℝ) ^ κ := by positivity
  have hs0 : 0 ≤ Real.sqrt (Real.pi / (6 * m)) := Real.sqrt_nonneg _
  have hi0 : 0 ≤ ((1 - 2 * ((m : ℝ) / n')) ^ s)⁻¹ := by
    apply inv_nonneg.mpr; linarith
  have hcA : 0 ≤ (0.71 : ℝ) ^ κ * K := mul_nonneg hc0 hK
  have h1 : ((1 - 2 * ((m : ℝ) / n')) ^ s)⁻¹ *
      (3 / 2 * (0.71 : ℝ) ^ κ * K * Real.sqrt (Real.pi / (6 * m))) ≤
      1.1 * (3 / 2 * ((0.71 : ℝ) ^ κ * K) * (0.7237 / Real.sqrt m)) := by
    have e : 3 / 2 * (0.71 : ℝ) ^ κ * K = 3 / 2 * ((0.71 : ℝ) ^ κ * K) := by ring
    rw [e]
    have h3 : 0 ≤ 3 / 2 * ((0.71 : ℝ) ^ κ * K) := mul_nonneg (by norm_num) hcA
    refine mul_le_mul hinv ?_ (mul_nonneg h3 hs0) (by norm_num)
    exact mul_le_mul_of_nonneg_left hsq h3
  refine h1.trans ?_
  have e2 : 1.1 * (3 / 2 * ((0.71 : ℝ) ^ κ * K) * (0.7237 / Real.sqrt m)) =
      (1.1 * (3 / 2) * 0.7237 * ((0.71 : ℝ) ^ κ * K)) / Real.sqrt m := by ring
  have hkp : (0 : ℝ) < (κ : ℝ) + 1 := by linarith
  rw [e2, div_le_div_iff₀ hS (mul_pos (mul_pos (by norm_num) hkp) hS)]
  have this : 40 * ((κ : ℝ) + 1) * ((0.71 : ℝ) ^ κ * K) ≤ 2 / 5 := by nlinarith [hKb]
  nlinarith [mul_nonneg hS.le (sub_nonneg.2 this)]
