/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.p245j_ap_window`, Prove2Me theorem f3279ec0-80bc-523d-8b11-970cfdef0554
  https://prove2.me/theorems/f3279ec0-80bc-523d-8b11-970cfdef0554
Submission a3facea3-fee8-4175-8c64-d195311b2079 by vincentmele,
  submitted 2026-12-27 03:21 UTC, accepted 2026-12-27 03:22 UTC.
Statement by vincentmele, published 2026-12-27 03:19 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 03:22 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_p245j_ap_window`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import Theorems.Thm_L2MinusVanishing_lemma_4_5_siegel_walfisz_pi

open L2MinusVanishing

namespace P245JAP

private lemma li_nonneg {x : ℝ} (hx : 2 ≤ x) : 0 ≤ li x := by
  unfold li
  apply intervalIntegral.integral_nonneg hx
  intro t ht
  have : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
  positivity

private lemma integrable_inv_log {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t : ℝ => 1 / Real.log t) MeasureTheory.volume 2 x := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hx]
  apply continuousOn_const.div
  · exact Real.continuousOn_log.mono (fun t ht => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [ht.1])
  · intro t ht; exact (Real.log_pos (by linarith [ht.1])).ne'

/-- `li (2w) - li w ≥ w / log (2w)`. -/
private lemma li_diff {w : ℝ} (hw : 2 ≤ w) : w / Real.log (2 * w) ≤ li (2 * w) - li w := by
  have h2w : 2 ≤ 2 * w := by linarith
  have hl : 0 < Real.log (2 * w) := Real.log_pos (by linarith)
  have hsub : li (2 * w) - li w = ∫ t in w..(2 * w), 1 / Real.log t := by
    unfold li
    exact intervalIntegral.integral_interval_sub_left (integrable_inv_log h2w) (integrable_inv_log hw)
  rw [hsub]
  have hint : IntervalIntegrable (fun t : ℝ => 1 / Real.log t) MeasureTheory.volume w (2 * w) :=
    IntervalIntegrable.mono_set (integrable_inv_log h2w) (by
      intro t ht
      rw [Set.uIcc_of_le (by linarith)] at ht
      rw [Set.uIcc_of_le h2w]
      exact ⟨by linarith [ht.1], ht.2⟩)
  have hmono : ∫ t in w..(2 * w), 1 / Real.log (2 * w) ≤ ∫ t in w..(2 * w), 1 / Real.log t := by
    apply intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hint
    intro t ht
    have h2 : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    exact one_div_le_one_div_of_le h2 (Real.log_le_log (by linarith [ht.1]) ht.2)
  rw [intervalIntegral.integral_const] at hmono
  simp only [smul_eq_mul] at hmono
  calc w / Real.log (2 * w) = (2 * w - w) * (1 / Real.log (2 * w)) := by ring
    _ ≤ _ := hmono

end P245JAP

open P245JAP in
theorem _root_.P2MRelease.sol_L2MinusVanishing_p245j_ap_window (q : ℕ) (a : ℤ) (hq : 1 ≤ q) (ha : IsCoprime a (q : ℤ)) :
    ∃ w₀ : ℝ, ∀ w : ℝ, w₀ ≤ w →
      ∃ p : ℕ, p.Prime ∧ (p : ℤ) ≡ a [ZMOD q] ∧ w < (p : ℝ) ∧ (p : ℝ) ≤ 2 * w := by
  obtain ⟨C, hC⟩ := lemma_4_5_siegel_walfisz_pi 2 (by norm_num)
  have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 (by omega)
  set φq : ℝ := (Nat.totient q : ℝ) with hφq
  set C' : ℝ := max C 1 with hC'
  have hC'pos : 0 < C' := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨max 2 (Real.exp (6 * C' * φq + 1)), ?_⟩
  intro w hw
  have hw2 : 2 ≤ w := le_trans (le_max_left _ _) hw
  have hwexp : Real.exp (6 * C' * φq + 1) ≤ w := le_trans (le_max_right _ _) hw
  have hw0 : 0 < w := by linarith
  by_contra hno
  have hno' : ∀ p : ℕ, p.Prime → (p : ℤ) ≡ a [ZMOD q] → ¬ (w < (p : ℝ) ∧ (p : ℝ) ≤ 2 * w) := by
    intro p hp hpa h
    exact hno ⟨p, hp, hpa, h.1, h.2⟩
  -- the count does not grow
  have hle : (piAP (2 * w) q a : ℝ) ≤ piAP w q a := by
    have : piAP (2 * w) q a ≤ piAP w q a := by
      unfold piAP
      apply Finset.card_le_card
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      obtain ⟨⟨h1, h2⟩, hpp, hpa⟩ := hp
      refine ⟨⟨h1, ?_⟩, hpp, hpa⟩
      by_contra hlt
      have hlt' : w < (p : ℝ) := by
        have : ⌊w⌋₊ < p := by omega
        exact (Nat.floor_lt hw0.le).1 this
      have hp2 : (p : ℝ) ≤ 2 * w := by
        have : (p : ℝ) ≤ ⌊2 * w⌋₊ := by exact_mod_cast h2
        exact this.trans (Nat.floor_le (by linarith))
      exact hno' p hpp hpa ⟨hlt', hp2⟩
    exact_mod_cast this
  have hA := hC q w a hq hw2 ha
  have hB := hC q (2 * w) a hq (by linarith) ha
  have hlogw : 0 < Real.log w := Real.log_pos (by linarith)
  have hlog2w : Real.log (2 * w) = Real.log 2 + Real.log w := by
    rw [Real.log_mul (by norm_num) hw0.ne']
  have hlog2 : Real.log 2 ≤ Real.log w := Real.log_le_log (by norm_num) hw2
  have hldiff := li_diff hw2
  -- bounds
  have hCw : |(piAP w q a : ℝ) - li w / φq| ≤ C' * w / Real.log w ^ (2 : ℝ) := by
    refine hA.trans ?_
    apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hw0.le)
    positivity
  have hC2w : |(piAP (2 * w) q a : ℝ) - li (2 * w) / φq| ≤
      C' * (2 * w) / Real.log (2 * w) ^ (2 : ℝ) := by
    refine hB.trans ?_
    apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
    exact (Real.rpow_nonneg (Real.log_pos (by linarith)).le _)
  rw [Real.rpow_two] at hCw hC2w
  have hlogw_le : Real.log w ^ 2 ≤ Real.log (2 * w) ^ 2 := by
    apply pow_le_pow_left₀ hlogw.le; rw [hlog2w]; linarith [Real.log_pos (by norm_num : (1:ℝ) < 2)]
  -- (li(2w) - li w)/φ ≤ C'(2w/log²(2w) + w/log²w) ≤ 3 C' w / log² w
  have h3 : (li (2 * w) - li w) / φq ≤ 3 * C' * w / Real.log w ^ 2 := by
    have e1 := (abs_le.1 hCw)
    have e2 := (abs_le.1 hC2w)
    have f1 : C' * (2 * w) / Real.log (2 * w) ^ 2 ≤ C' * (2 * w) / Real.log w ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hlogw_le
    have : (li (2 * w) - li w) / φq = li (2 * w) / φq - li w / φq := by ring
    rw [this]
    have e3 : C' * (2 * w) / Real.log w ^ 2 + C' * w / Real.log w ^ 2 = 3 * C' * w / Real.log w ^ 2 := by
      ring
    linarith [e1.1, e1.2, e2.1, e2.2]
  -- w/(2 φ log w) ≤ (li(2w) - li w)/φ
  have h4 : w / (2 * Real.log w) / φq ≤ (li (2 * w) - li w) / φq := by
    apply div_le_div_of_nonneg_right _ hφ.le
    refine le_trans ?_ hldiff
    apply div_le_div_of_nonneg_left hw0.le (Real.log_pos (by linarith)) (by rw [hlog2w]; linarith)
  have h5 : w / (2 * Real.log w) / φq ≤ 3 * C' * w / Real.log w ^ 2 := h4.trans h3
  -- contradiction: log w ≤ 6 C' φ
  have h6 : Real.log w ≤ 6 * C' * φq := by
    have : w / (2 * Real.log w) / φq = w / (2 * Real.log w * φq) := by rw [div_div]
    rw [this, div_le_div_iff₀ (by positivity) (by positivity)] at h5
    have h7 : w * Real.log w ^ 2 ≤ 3 * C' * w * (2 * Real.log w * φq) := h5
    have h8 : w * Real.log w * (Real.log w) ≤ w * Real.log w * (6 * C' * φq) := by nlinarith
    exact le_of_mul_le_mul_left h8 (by positivity)
  have h9 : 6 * C' * φq + 1 ≤ Real.log w := by
    have := Real.log_le_log (Real.exp_pos _) hwexp
    rwa [Real.log_exp] at this
  linarith
