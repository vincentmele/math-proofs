/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichaelOmega.p217e_numk`, Prove2Me theorem 85f3ece0-03a7-5181-8bdc-b89f4877334a
  https://prove2.me/theorems/85f3ece0-03a7-5181-8bdc-b89f4877334a
Submission 662c0599-8ecf-4835-b208-25f53d3f0866 by vincentmele,
  submitted 2026-12-25 04:40 UTC, accepted 2026-12-25 04:41 UTC.
Statement by vincentmele, published 2026-12-25 04:38 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-25 04:41 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichaelOmega_p217e_numk`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
open ABCarmichael

namespace ABCarmichaelOmega

private theorem p217e_numk_sqrt (m : ℕ) (hm : 1 ≤ m) :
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

private theorem p217e_numk_bern (k n' m : ℕ) (hm : 1 ≤ m) (h4 : 4 * m ≤ n')
    (hρ : 16 * (k : ℝ) * m ≤ 0.24 * n') :
    (0.88 : ℝ) ≤ (1 - 2 * ((m : ℝ) / n')) ^ (4 * k) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h4' : 4 * (m : ℝ) ≤ n' := by exact_mod_cast h4
  have hn : (0 : ℝ) < n' := by linarith
  have hr : (m : ℝ) / n' ≤ 1 / 4 := by
    rw [div_le_iff₀ hn]; linarith
  have hr0 : 0 ≤ (m : ℝ) / n' := by positivity
  have hb := one_add_mul_le_pow (a := -2 * ((m : ℝ) / n')) (by linarith) (4 * k)
  have h5 : (k : ℝ) * ((m : ℝ) / n') ≤ 0.24 / 16 := by
    rw [← mul_div_assoc, div_le_iff₀ hn]; linarith
  have h6 : 1 + ((4 * k : ℕ) : ℝ) * (-2 * ((m : ℝ) / n')) = 1 - 8 * ((k : ℝ) * ((m : ℝ) / n')) := by
    push_cast; ring
  have h7 : 1 + -2 * ((m : ℝ) / n') = 1 - 2 * ((m : ℝ) / n') := by ring
  rw [h6, h7] at hb
  linarith

private theorem p217e_numk_main (x : ℝ) (N k n' m : ℕ) (hx : 1 < x) (hlam : 0 < Real.log x) (hN : 0 < N)
    (hk : 1 ≤ k) (hm : 1 ≤ m) (hn' : n' + 4 * k = N) (h4 : 4 * m ≤ n')
    (hρ : 16 * (k : ℝ) * m ≤ 0.24 * n')
    (hKb : 60 * ((k : ℝ) + 1) * (135 * x / (N * Real.log x)) * (0.71 : ℝ) ^ k ≤ 1) :
    ((1 - 2 * ((m : ℝ) / n')) ^ (N - n'))⁻¹ *
      (3 / 2 * (0.71 : ℝ) ^ k * (15 * x / ((1 / 3 : ℝ) ^ 2 * N * Real.log x)) *
        Real.sqrt (Real.pi / (6 * m))) ≤ 1 / (40 * ((k : ℝ) + 1) * Real.sqrt m) := by
  have hNn : N - n' = 4 * k := by omega
  rw [hNn]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hS : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm'
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hB := p217e_numk_bern k n' m hm h4 hρ
  have hinv : ((1 - 2 * ((m : ℝ) / n')) ^ (4 * k))⁻¹ ≤ 1.14 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    have h11 : ((1.14 : ℝ))⁻¹ ≤ 0.88 := by norm_num
    exact h11.trans hB
  have hsq := p217e_numk_sqrt m hm
  have hx0 : 0 < x := by linarith
  have hA : 15 * x / ((1 / 3 : ℝ) ^ 2 * N * Real.log x) = 135 * x / (N * Real.log x) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]; ring
  rw [hA]
  have hA0 : 0 ≤ 135 * x / (N * Real.log x) := div_nonneg (by positivity) (by positivity)
  set A := 135 * x / (N * Real.log x) with hAdef
  have hc0 : 0 ≤ (0.71 : ℝ) ^ k := by positivity
  have hs0 : 0 ≤ Real.sqrt (Real.pi / (6 * m)) := Real.sqrt_nonneg _
  have hi0 : 0 ≤ ((1 - 2 * ((m : ℝ) / n')) ^ (4 * k))⁻¹ := by
    apply inv_nonneg.mpr; linarith
  have hcA : 0 ≤ (0.71 : ℝ) ^ k * A := mul_nonneg hc0 hA0
  have h1 : ((1 - 2 * ((m : ℝ) / n')) ^ (4 * k))⁻¹ *
      (3 / 2 * (0.71 : ℝ) ^ k * A * Real.sqrt (Real.pi / (6 * m))) ≤
      1.14 * (3 / 2 * ((0.71 : ℝ) ^ k * A) * (0.7237 / Real.sqrt m)) := by
    have e : 3 / 2 * (0.71 : ℝ) ^ k * A = 3 / 2 * ((0.71 : ℝ) ^ k * A) := by ring
    rw [e]
    have h3 : 0 ≤ 3 / 2 * ((0.71 : ℝ) ^ k * A) := mul_nonneg (by norm_num) hcA
    refine mul_le_mul hinv ?_ (mul_nonneg h3 hs0) (by norm_num)
    exact mul_le_mul_of_nonneg_left hsq h3
  refine h1.trans ?_
  have e2 : 1.14 * (3 / 2 * ((0.71 : ℝ) ^ k * A) * (0.7237 / Real.sqrt m)) =
      (1.14 * (3 / 2) * 0.7237 * ((0.71 : ℝ) ^ k * A)) / Real.sqrt m := by ring
  have hkp : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  rw [e2, div_le_div_iff₀ hS (mul_pos (mul_pos (by norm_num) hkp) hS)]
  have this : 40 * ((k : ℝ) + 1) * ((0.71 : ℝ) ^ k * A) ≤ 2 / 3 := by nlinarith [hKb]
  nlinarith [mul_nonneg hS.le (sub_nonneg.2 this)]

end ABCarmichaelOmega

open ABCarmichaelOmega

theorem _root_.P2MRelease.sol_ABCarmichaelOmega_p217e_numk (x : ℝ) (N k n' m : ℕ) (hx : 1 < x) (hlam : 0 < Real.log x) (hN : 0 < N)
    (hk : 1 ≤ k) (hm : 1 ≤ m) (hn' : n' + 4 * k = N) (h4 : 4 * m ≤ n')
    (hρ : 16 * (k : ℝ) * m ≤ 0.24 * n')
    (hKb : 60 * ((k : ℝ) + 1) * (135 * x / (N * Real.log x)) * (0.71 : ℝ) ^ k ≤ 1) :
    ((1 - 2 * ((m : ℝ) / n')) ^ (N - n'))⁻¹ *
      (3 / 2 * (0.71 : ℝ) ^ k * (15 * x / ((1 / 3 : ℝ) ^ 2 * N * Real.log x)) *
        Real.sqrt (Real.pi / (6 * m))) ≤ 1 / (40 * ((k : ℝ) + 1) * Real.sqrt m) :=
  p217e_numk_main x N k n' m hx hlam hN hk hm hn' h4 hρ hKb
