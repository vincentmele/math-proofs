/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.p245e_li_facts`, Prove2Me theorem 3cf73688-62ff-5290-bb0a-67e0a52d6031
  https://prove2.me/theorems/3cf73688-62ff-5290-bb0a-67e0a52d6031
Submission c6842b2c-987e-4d46-9a17-c84c25da2be1 by vincentmele,
  submitted 2026-12-27 01:52 UTC, accepted 2026-12-27 01:55 UTC.
Statement by vincentmele, published 2026-12-27 01:42 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 01:55 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_p245e_li_facts`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing

open L2MinusVanishing

namespace P245EliF

private lemma li_le {y : ℝ} (hy : 2 ≤ y) : li y ≤ y / Real.log 2 := by
  unfold li
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc ∫ t in (2 : ℝ)..y, 1 / Real.log t ≤ ∫ t in (2 : ℝ)..y, 1 / Real.log 2 := by
        apply intervalIntegral.integral_mono_on hy
        · apply ContinuousOn.intervalIntegrable
          apply ContinuousOn.div continuousOn_const (Real.continuousOn_log.mono ?_)
          · intro t ht
            rw [Set.uIcc_of_le hy] at ht
            exact (Real.log_pos (by linarith [ht.1])).ne'
          · intro t ht
            rw [Set.uIcc_of_le hy] at ht
            simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
            linarith [ht.1]
        · exact intervalIntegrable_const
        · intro t ht
          apply one_div_le_one_div_of_le hl
          exact Real.log_le_log (by norm_num) ht.1
    _ = (y - 2) / Real.log 2 := by simp [div_eq_mul_inv]
    _ ≤ y / Real.log 2 := by
        apply div_le_div_of_nonneg_right _ hl.le
        linarith

private lemma li_ge {t : ℝ} (ht : 2 ≤ t) : (t - 2) / Real.log t ≤ li t := by
  unfold li
  have hl : 0 < Real.log t := Real.log_pos (by linarith)
  calc (t - 2) / Real.log t = ∫ s in (2 : ℝ)..t, 1 / Real.log t := by simp [div_eq_mul_inv]
    _ ≤ ∫ s in (2 : ℝ)..t, 1 / Real.log s := by
        apply intervalIntegral.integral_mono_on ht
        · exact intervalIntegrable_const
        · apply ContinuousOn.intervalIntegrable
          apply ContinuousOn.div continuousOn_const (Real.continuousOn_log.mono ?_)
          · intro s hs
            rw [Set.uIcc_of_le ht] at hs
            exact (Real.log_pos (by linarith [hs.1])).ne'
          · intro s hs
            rw [Set.uIcc_of_le ht] at hs
            simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
            linarith [hs.1]
        · intro s hs
          have hs0 : 0 < Real.log s := Real.log_pos (by linarith [hs.1])
          exact one_div_le_one_div_of_le hs0 (Real.log_le_log (by linarith [hs.1]) hs.2)

private lemma four_log_le_sqrt {t : ℝ} (ht : 65536 ≤ t) : 4 * Real.log t ≤ Real.sqrt t := by
  have ht0 : 0 < t := by linarith
  have h := Real.log_le_rpow_div ht0.le (show (0 : ℝ) < 1 / 4 by norm_num)
  have h4 : (16 : ℝ) ≤ t ^ (1 / 4 : ℝ) := by
    have : (65536 : ℝ) ^ (1 / 4 : ℝ) = 16 := by
      rw [show (65536 : ℝ) = 16 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [← this]
    exact Real.rpow_le_rpow (by norm_num) ht (by norm_num)
  have hs : Real.sqrt t = t ^ (1 / 4 : ℝ) * t ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add ht0, Real.sqrt_eq_rpow]; norm_num
  have : Real.log t ≤ 4 * t ^ (1 / 4 : ℝ) := by
    calc Real.log t ≤ t ^ (1 / 4 : ℝ) / (1 / 4) := h
      _ = 4 * t ^ (1 / 4 : ℝ) := by field_simp
  rw [hs]
  nlinarith

end P245EliF

open P245EliF in
theorem _root_.P2MRelease.sol_L2MinusVanishing_p245e_li_facts : ∃ t₂ : ℝ, 2 ≤ t₂ ∧ ∀ t : ℝ, t₂ ≤ t →
    1 ≤ Real.log (li t / 2) ∧ li t / 2 ≤ t ∧ Real.log t / 2 ≤ Real.log (li t / 2) ∧
      t ≤ 8 * (li t / 2 * Real.log (li t / 2)) ∧ t ≤ 4 * (li t / 2) * Real.log t := by
  refine ⟨65536, by norm_num, ?_⟩
  intro t ht
  have ht2 : 2 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have hlt : 0 < Real.log t := Real.log_pos (by linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2 := Real.log_two_gt_d9
  have hX2 : t / (4 * Real.log t) ≤ li t / 2 := by
    have h1 := li_ge ht2
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (t - 2) / Real.log t * Real.log t = t - 2 := by field_simp
    have h2 : (t - 2) ≤ li t * Real.log t := by
      calc t - 2 = (t - 2) / Real.log t * Real.log t := this.symm
        _ ≤ li t * Real.log t := mul_le_mul_of_nonneg_right h1 hlt.le
    nlinarith
  have hsq : Real.sqrt t ≤ t / (4 * Real.log t) := by
    rw [le_div_iff₀ (by positivity)]
    have h4 := four_log_le_sqrt ht
    have hs : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
    have hsp : 0 < Real.sqrt t := Real.sqrt_pos.2 ht0
    nlinarith
  have hXs : Real.sqrt t ≤ li t / 2 := hsq.trans hX2
  have hlogX : Real.log t / 2 ≤ Real.log (li t / 2) := by
    have := Real.log_le_log (Real.sqrt_pos.2 ht0) hXs
    rwa [Real.log_sqrt ht0.le] at this
  have hlog16 : 16 * Real.log 2 ≤ Real.log t := by
    have := Real.log_le_log (by norm_num) ht
    rwa [show (65536 : ℝ) = 2 ^ 16 by norm_num, Real.log_pow] at this
  refine ⟨by push_cast at hlog16; linarith, ?_, hlogX, ?_, ?_⟩
  · have := li_le ht2
    have h1 : t / Real.log 2 ≤ 2 * t := by
      rw [div_le_iff₀ hl2]; nlinarith
    linarith
  · have hXpos : 0 < li t / 2 := by
      have : 0 < Real.sqrt t := Real.sqrt_pos.2 ht0
      linarith
    calc t = t / (4 * Real.log t) * (4 * Real.log t) := by field_simp
      _ ≤ (li t / 2) * (4 * Real.log t) := mul_le_mul_of_nonneg_right hX2 (by positivity)
      _ ≤ (li t / 2) * (8 * Real.log (li t / 2)) := by
          apply mul_le_mul_of_nonneg_left _ hXpos.le
          linarith
      _ = 8 * (li t / 2 * Real.log (li t / 2)) := by ring
  · have : 0 < Real.sqrt t := Real.sqrt_pos.2 ht0
    calc t = t / (4 * Real.log t) * (4 * Real.log t) := by field_simp
      _ ≤ (li t / 2) * (4 * Real.log t) := mul_le_mul_of_nonneg_right hX2 (by positivity)
      _ = 4 * (li t / 2) * Real.log t := by ring
