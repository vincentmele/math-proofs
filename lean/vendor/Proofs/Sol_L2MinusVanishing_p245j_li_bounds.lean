/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.p245j_li_bounds`, Prove2Me theorem 98c472fc-fb58-5aa6-861d-ddb3c155cd78
  https://prove2.me/theorems/98c472fc-fb58-5aa6-861d-ddb3c155cd78
Submission 79e9909a-40cc-448b-8416-6ecbeac5eb4a by vincentmele,
  submitted 2026-12-27 03:16 UTC, accepted 2026-12-27 03:16 UTC.
Statement by vincentmele, published 2026-12-27 03:07 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 03:16 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_p245j_li_bounds`;
  11 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing

open L2MinusVanishing

namespace P245JLi

private lemma integrable_inv_log {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t : ℝ => 1 / Real.log t) MeasureTheory.volume 2 x := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hx]
  apply continuousOn_const.div
  · exact Real.continuousOn_log.mono (fun t ht => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [ht.1])
  · intro t ht; exact (Real.log_pos (by linarith [ht.1])).ne'

private lemma li_nonneg {x : ℝ} (hx : 2 ≤ x) : 0 ≤ li x := by
  unfold li
  apply intervalIntegral.integral_nonneg hx
  intro t ht
  have : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
  positivity

private lemma li_le {x : ℝ} (hx : 2 ≤ x) : li x ≤ x / Real.log 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold li
  have hmono : ∫ t in (2:ℝ)..x, 1 / Real.log t ≤ ∫ t in (2:ℝ)..x, 1 / Real.log 2 := by
    apply intervalIntegral.integral_mono_on hx (integrable_inv_log hx)
    · exact intervalIntegrable_const
    · intro t ht
      have h2 : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
      exact one_div_le_one_div_of_le hl2 (Real.log_le_log (by norm_num) ht.1)
  rw [intervalIntegral.integral_const] at hmono
  simp only [smul_eq_mul] at hmono
  calc _ ≤ (x - 2) * (1 / Real.log 2) := hmono
    _ ≤ x * (1 / Real.log 2) := by
        apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = x / Real.log 2 := by ring

/-- `li x ≥ (x - 2) / log x`. -/
private lemma li_ge {x : ℝ} (hx : 2 ≤ x) : (x - 2) / Real.log x ≤ li x := by
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  unfold li
  have hmono : ∫ t in (2:ℝ)..x, 1 / Real.log x ≤ ∫ t in (2:ℝ)..x, 1 / Real.log t := by
    apply intervalIntegral.integral_mono_on hx intervalIntegrable_const (integrable_inv_log hx)
    intro t ht
    have h2 : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    exact one_div_le_one_div_of_le h2 (Real.log_le_log (by linarith [ht.1]) ht.2)
  rw [intervalIntegral.integral_const] at hmono
  simp only [smul_eq_mul] at hmono
  calc (x - 2) / Real.log x = (x - 2) * (1 / Real.log x) := by ring
    _ ≤ _ := hmono

/-- the comparison function `G t = t / log t + 1000 t / log t ^ 2` and its derivative. -/
private noncomputable def G (t : ℝ) : ℝ := t / Real.log t + 1000 * (t / Real.log t ^ 2)
private noncomputable def G' (t : ℝ) : ℝ :=
  1 / Real.log t - 1 / Real.log t ^ 2 + 1000 * (1 / Real.log t ^ 2 - 2 / Real.log t ^ 3)

private lemma hasDerivAt_G {t : ℝ} (ht : 1 < t) : HasDerivAt G (G' t) t := by
  have h0 : t ≠ 0 := by linarith
  have hl : 0 < Real.log t := Real.log_pos ht
  have hlog : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log h0
  have h1 : HasDerivAt (fun s => s / Real.log s) ((1 * Real.log t - t * t⁻¹) / Real.log t ^ 2) t :=
    (hasDerivAt_id t).div hlog hl.ne'
  have h2 : HasDerivAt (fun s => s / Real.log s ^ 2)
      ((1 * Real.log t ^ 2 - t * (2 * Real.log t * t⁻¹)) / (Real.log t ^ 2) ^ 2) t := by
    have := hlog.pow 2
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at this
    exact (hasDerivAt_id t).div this (by positivity)
  have h3 := h1.add (h2.const_mul 1000)
  have hfun : G = fun s => s / Real.log s + 1000 * (s / Real.log s ^ 2) := rfl
  rw [hfun]
  refine h3.congr_deriv ?_
  unfold G'
  field_simp

private lemma G'_ge {t : ℝ} (ht : 8 ≤ t) : 1 / Real.log t ≤ G' t := by
  have hl8 : 2.07 ≤ Real.log t := by
    have h2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
    have : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    have := Real.log_le_log (by norm_num) ht
    linarith
  have hl : 0 < Real.log t := by linarith
  unfold G'
  have : 0 ≤ 999 / Real.log t ^ 2 - 2000 / Real.log t ^ 3 := by
    rw [div_sub_div _ _ (by positivity) (by positivity)]
    apply div_nonneg _ (by positivity)
    nlinarith [pow_pos hl 3, pow_pos hl 2, mul_pos (pow_pos hl 2) hl]
  have e : 1000 * (1 / Real.log t ^ 2 - 2 / Real.log t ^ 3) - 1 / Real.log t ^ 2 =
      999 / Real.log t ^ 2 - 2000 / Real.log t ^ 3 := by ring
  linarith

private lemma G_cont_on {t : ℝ} (ht : 8 ≤ t) : IntervalIntegrable G' MeasureTheory.volume 8 t := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le ht]
  intro s hs
  have hl : 0 < Real.log s := Real.log_pos (by linarith [hs.1])
  have hc : ContinuousAt Real.log s := Real.continuousAt_log (by linarith [hs.1])
  unfold G'
  apply ContinuousAt.continuousWithinAt
  have hne : Real.log s ≠ 0 := hl.ne'
  have hne2 : Real.log s ^ 2 ≠ 0 := by positivity
  have hne3 : Real.log s ^ 3 ≠ 0 := by positivity
  have hs0 : s ≠ 0 := by linarith [hs.1]
  fun_prop (disch := assumption)

private lemma li_upper {t : ℝ} (ht : 8 ≤ t) : li t ≤ G t := by
  have h8 : (2 : ℝ) ≤ 8 := by norm_num
  have hsplit : li t = li 8 + ∫ s in (8:ℝ)..t, 1 / Real.log s := by
    unfold li
    rw [intervalIntegral.integral_add_adjacent_intervals (integrable_inv_log h8)]
    exact (integrable_inv_log (show (2:ℝ) ≤ t by linarith)).mono_set (by
      intro s hs
      rw [Set.uIcc_of_le ht] at hs
      rw [Set.uIcc_of_le (by linarith)]
      exact ⟨by linarith [hs.1], hs.2⟩)
  have hint : IntervalIntegrable (fun s : ℝ => 1 / Real.log s) MeasureTheory.volume 8 t :=
    (integrable_inv_log (show (2:ℝ) ≤ t by linarith)).mono_set (by
      intro s hs
      rw [Set.uIcc_of_le ht] at hs
      rw [Set.uIcc_of_le (by linarith)]
      exact ⟨by linarith [hs.1], hs.2⟩)
  have hFTC : ∫ s in (8:ℝ)..t, G' s = G t - G 8 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => by
      rw [Set.uIcc_of_le ht] at hs
      exact hasDerivAt_G (by linarith [hs.1])) (G_cont_on ht)
  have hmono : ∫ s in (8:ℝ)..t, 1 / Real.log s ≤ ∫ s in (8:ℝ)..t, G' s :=
    intervalIntegral.integral_mono_on ht hint (G_cont_on ht) (fun s hs => G'_ge hs.1)
  have hl8 : li 8 ≤ G 8 := by
    have h1 := li_le (show (2:ℝ) ≤ 8 by norm_num)
    have hl2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
    have h2 : 8 / Real.log 2 ≤ 12 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hl3 : Real.log 8 ≤ 7 := by
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 8 by norm_num); linarith
    have hl3' : 0 < Real.log 8 := Real.log_pos (by norm_num)
    have h3 : 0 ≤ 8 / Real.log 8 := by positivity
    have h4 : 8 / 49 ≤ 8 / Real.log 8 ^ 2 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      nlinarith
    unfold G
    nlinarith
  rw [hsplit]; linarith

private lemma sqrt_le_li {t : ℝ} (ht : 6561 ≤ t) : Real.sqrt t ≤ li t / 2 := by
  have ht0 : 0 < t := by linarith
  set r := Real.sqrt (Real.sqrt t) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr4 : r ^ 4 = t := by
    have h1 : r ^ 2 = Real.sqrt t := Real.sq_sqrt (Real.sqrt_nonneg _)
    have h2 : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht0.le
    calc r ^ 4 = (r ^ 2) ^ 2 := by ring
      _ = t := by rw [h1, h2]
  have hsq : Real.sqrt t = r ^ 2 := by
    rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
  have hr9 : 9 ≤ r := by
    by_contra h
    have h' : r < 9 := not_le.1 h
    have : r ^ 4 < 9 ^ 4 := by
      apply pow_lt_pow_left₀ h' hr0 (by norm_num)
    linarith
  have hrpos : 0 < r := by linarith
  have hlog : Real.log t ≤ 4 * r := by
    have : Real.log t = 4 * Real.log r := by
      rw [← hr4, Real.log_pow]; norm_num
    have h2 := Real.log_le_sub_one_of_pos hrpos
    linarith
  have hlogpos : 0 < Real.log t := Real.log_pos (by linarith)
  have hli := li_ge (show 2 ≤ t by linarith)
  rw [hsq]
  have hb : (t - 2) / (4 * r) ≤ (t - 2) / Real.log t :=
    div_le_div_of_nonneg_left (by linarith) hlogpos hlog
  have hc : 2 * r ^ 2 ≤ (t - 2) / (4 * r) := by
    rw [le_div_iff₀ (by positivity), ← hr4]
    nlinarith [pow_pos hrpos 3, mul_pos (pow_pos hrpos 3) (show (0:ℝ) < r - 8 by linarith)]
  linarith

end P245JLi

open P245JLi in
theorem _root_.P2MRelease.sol_L2MinusVanishing_p245j_li_bounds :
    ∃ T : ℝ, ∀ t : ℝ, T ≤ t →
      li t ≤ t / Real.log t * (1 + 1000 / Real.log t) ∧ Real.sqrt t ≤ li t / 2 := by
  refine ⟨6561, fun t ht => ⟨?_, sqrt_le_li ht⟩⟩
  have := li_upper (show (8:ℝ) ≤ t by linarith)
  have hl : 0 < Real.log t := Real.log_pos (by linarith)
  have e : t / Real.log t * (1 + 1000 / Real.log t) = G t := by
    unfold G; field_simp
  rw [e]; exact this
