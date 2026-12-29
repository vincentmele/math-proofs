/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichael.p186cp_count`, Prove2Me theorem 711ae822-0d2c-5296-a6a4-b6e4961f5881
  https://prove2.me/theorems/711ae822-0d2c-5296-a6a4-b6e4961f5881
Submission d0548502-2ed3-4719-8872-2d993c243dc9 by vincentmele,
  submitted 2026-12-23 04:48 UTC, accepted 2026-12-23 04:49 UTC.
Statement by vincentmele, published 2026-12-23 04:40 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 04:49 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichael_p186cp_count`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Theorems.Thm_ACarmichael_chernoff_binomial_tail
open Real Filter
open scoped Topology

namespace ABCarmichael

set_option maxHeartbeats 1000000 in
private theorem p186_count (P' : Finset ℕ) {k : ℕ} (qs : Fin k → ℕ) (m : ℕ) (hm : 0 < m)
    (hmn : m ≤ P'.card) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (M : ℕ) (hM : 0 < M) (g : ℤ)
    (hprob : 3 / (4 * (M : ℝ)) ≤ subsetProductProb P' qs ((m : ℝ) / P'.card) M g)
    (hch : 8 * (M : ℝ) * Real.exp (-(δ ^ 2 * m / 3)) ≤ 1) :
    (2 : ℝ) ^ k / (2 * M) * ((P'.card : ℝ) / m) ^ ((1 - δ) * m) ≤
      ((((P'.powerset ×ˢ (Finset.univ : Finset (Fin k)).powerset).filter
        (fun BK : Finset ℕ × Finset (Fin k) =>
          ((((∏ p ∈ BK.1, p) * ∏ j ∈ BK.2, qs j : ℕ)) : ZMod M) = (g : ZMod M) ∧
          (1 - δ) * m ≤ (BK.1.card : ℝ) ∧ (BK.1.card : ℝ) ≤ (1 + δ) * m)).card : ℕ) : ℝ) := by
  classical
  have hnpos : 0 < P'.card := lt_of_lt_of_le hm hmn
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hnR : (0 : ℝ) < P'.card := by exact_mod_cast hnpos
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (m : ℝ) / P'.card := ⟨_, rfl⟩
  rw [← hρ] at hprob
  have hρ0 : 0 < ρ := by rw [hρ]; exact div_pos hmR hnR
  have hρ1 : ρ ≤ 1 := by rw [hρ, div_le_one hnR]; exact_mod_cast hmn
  have hh0 : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
  have h2h : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by
    rw [← mul_pow]; norm_num
  have hu0 : ∀ B : Finset ℕ, 0 ≤ ρ ^ B.card * (1 - ρ) ^ (P'.card - B.card) := fun B => by
    have : 0 ≤ 1 - ρ := by linarith
    positivity
  have hρs : 0 < ρ ^ ((1 - δ) * (m : ℝ)) := Real.rpow_pos_of_pos hρ0 _
  -- Step 1: split the probability
  have hsplit : subsetProductProb P' qs ρ M g ≤
      ∑ B ∈ P'.powerset, ∑ K ∈ (Finset.univ : Finset (Fin k)).powerset,
        ((if ((((∏ p ∈ B, p) * ∏ j ∈ K, qs j : ℕ)) : ZMod M) = (g : ZMod M) ∧
            ((1 - δ) * m ≤ (B.card : ℝ) ∧ (B.card : ℝ) ≤ (1 + δ) * m)
          then ρ ^ ((1 - δ) * (m : ℝ)) * (1 / 2 : ℝ) ^ k else 0) +
         (if ¬ ((1 - δ) * m ≤ (B.card : ℝ) ∧ (B.card : ℝ) ≤ (1 + δ) * m)
          then ρ ^ B.card * (1 - ρ) ^ (P'.card - B.card) * (1 / 2 : ℝ) ^ k else 0)) := by
    unfold subsetProductProb
    refine Finset.sum_le_sum (fun B hB => Finset.sum_le_sum (fun K hK => ?_))
    by_cases hr : ((1 - δ) * m ≤ (B.card : ℝ) ∧ (B.card : ℝ) ≤ (1 + δ) * m)
    · have hwB : ρ ^ B.card * (1 - ρ) ^ (P'.card - B.card) ≤ ρ ^ ((1 - δ) * (m : ℝ)) := by
        have h1 : ρ ^ B.card ≤ ρ ^ ((1 - δ) * (m : ℝ)) := by
          have := Real.rpow_le_rpow_of_exponent_ge hρ0 hρ1 hr.1
          simpa [Real.rpow_natCast] using this
        have h2 : (1 - ρ) ^ (P'.card - B.card) ≤ 1 :=
          pow_le_one₀ (by linarith) (by linarith)
        calc ρ ^ B.card * (1 - ρ) ^ (P'.card - B.card) ≤ ρ ^ ((1 - δ) * (m : ℝ)) * 1 :=
              mul_le_mul h1 h2 (by positivity) hρs.le
          _ = _ := mul_one _
      by_cases hc : ((((∏ p ∈ B, p) * ∏ j ∈ K, qs j : ℕ)) : ZMod M) = (g : ZMod M)
      · rw [if_pos hc, if_pos (And.intro hc hr), if_neg (not_not_intro hr)]
        have := mul_le_mul_of_nonneg_right hwB hh0.le
        linarith
      · rw [if_neg hc, if_neg (not_and_of_not_left _ hc), if_neg (not_not_intro hr)]
        simp
    · by_cases hc : ((((∏ p ∈ B, p) * ∏ j ∈ K, qs j : ℕ)) : ZMod M) = (g : ZMod M)
      · rw [if_pos hc, if_neg (not_and_of_not_right _ hr), if_pos hr]
        linarith
      · rw [if_neg hc, if_neg (not_and_of_not_left _ hc), if_pos hr]
        have := mul_nonneg (hu0 B) hh0.le
        linarith
  -- the Good set and its cardinality as a double sum
  have hGoodcard : ((((P'.powerset ×ˢ (Finset.univ : Finset (Fin k)).powerset).filter
        (fun BK : Finset ℕ × Finset (Fin k) =>
          ((((∏ p ∈ BK.1, p) * ∏ j ∈ BK.2, qs j : ℕ)) : ZMod M) = (g : ZMod M) ∧
          (1 - δ) * m ≤ (BK.1.card : ℝ) ∧ (BK.1.card : ℝ) ≤ (1 + δ) * m)).card : ℕ) : ℝ) =
      ∑ B ∈ P'.powerset, ∑ K ∈ (Finset.univ : Finset (Fin k)).powerset,
        (if ((((∏ p ∈ B, p) * ∏ j ∈ K, qs j : ℕ)) : ZMod M) = (g : ZMod M) ∧
            ((1 - δ) * m ≤ (B.card : ℝ) ∧ (B.card : ℝ) ≤ (1 + δ) * m) then (1 : ℝ) else 0) := by
    rw [Finset.card_filter, Finset.sum_product]
    push_cast
    refine Finset.sum_congr rfl (fun B _ => Finset.sum_congr rfl (fun K _ => ?_))
    split_ifs <;> first | rfl | (exfalso; simp_all)
  have hsum1 : ∑ B ∈ P'.powerset, ∑ K ∈ (Finset.univ : Finset (Fin k)).powerset,
      (if ((((∏ p ∈ B, p) * ∏ j ∈ K, qs j : ℕ)) : ZMod M) = (g : ZMod M) ∧
            ((1 - δ) * m ≤ (B.card : ℝ) ∧ (B.card : ℝ) ≤ (1 + δ) * m)
          then ρ ^ ((1 - δ) * (m : ℝ)) * (1 / 2 : ℝ) ^ k else 0) =
      ρ ^ ((1 - δ) * (m : ℝ)) * (1 / 2 : ℝ) ^ k * (((P'.powerset ×ˢ
        (Finset.univ : Finset (Fin k)).powerset).filter
        (fun BK : Finset ℕ × Finset (Fin k) =>
          ((((∏ p ∈ BK.1, p) * ∏ j ∈ BK.2, qs j : ℕ)) : ZMod M) = (g : ZMod M) ∧
          (1 - δ) * m ≤ (BK.1.card : ℝ) ∧ (BK.1.card : ℝ) ≤ (1 + δ) * m)).card : ℕ) := by
    rw [hGoodcard, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun B _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun K _ => ?_)
    split_ifs <;> simp
  -- the bad part
  have hsum2 : ∑ B ∈ P'.powerset, ∑ K ∈ (Finset.univ : Finset (Fin k)).powerset,
      (if ¬ ((1 - δ) * m ≤ (B.card : ℝ) ∧ (B.card : ℝ) ≤ (1 + δ) * m)
        then ρ ^ B.card * (1 - ρ) ^ (P'.card - B.card) * (1 / 2 : ℝ) ^ k else 0) =
      ∑ j ∈ Finset.range (P'.card + 1), (P'.card.choose j : ℝ) *
        (if ¬ ((1 - δ) * m ≤ (j : ℝ) ∧ (j : ℝ) ≤ (1 + δ) * m) then
          ρ ^ j * (1 - ρ) ^ (P'.card - j) else 0) := by
    have e1 : ∀ B ∈ P'.powerset, ∑ K ∈ (Finset.univ : Finset (Fin k)).powerset,
        (if ¬ ((1 - δ) * m ≤ (B.card : ℝ) ∧ (B.card : ℝ) ≤ (1 + δ) * m)
          then ρ ^ B.card * (1 - ρ) ^ (P'.card - B.card) * (1 / 2 : ℝ) ^ k else 0) =
        (fun j : ℕ => (if ¬ ((1 - δ) * m ≤ (j : ℝ) ∧ (j : ℝ) ≤ (1 + δ) * m) then
          ρ ^ j * (1 - ρ) ^ (P'.card - j) else 0)) B.card := by
      intro B _
      beta_reduce
      rw [Finset.sum_const, Finset.card_powerset, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      by_cases hr : ((1 - δ) * m ≤ (B.card : ℝ) ∧ (B.card : ℝ) ≤ (1 + δ) * m)
      · simp only [if_neg (not_not_intro hr)]
        simp
      · simp only [if_pos hr]
        calc (2 : ℝ) ^ k * (ρ ^ B.card * (1 - ρ) ^ (P'.card - B.card) * (1 / 2 : ℝ) ^ k)
            = ρ ^ B.card * (1 - ρ) ^ (P'.card - B.card) * ((2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k) := by
              ring
          _ = _ := by rw [h2h, mul_one]
    calc _ = ∑ B ∈ P'.powerset, (fun j : ℕ => (if ¬ ((1 - δ) * m ≤ (j : ℝ) ∧
          (j : ℝ) ≤ (1 + δ) * m) then ρ ^ j * (1 - ρ) ^ (P'.card - j) else 0)) B.card :=
          Finset.sum_congr rfl e1
      _ = ∑ j ∈ Finset.range (P'.card + 1), P'.card.choose j •
          (fun j : ℕ => (if ¬ ((1 - δ) * m ≤ (j : ℝ) ∧ (j : ℝ) ≤ (1 + δ) * m) then
            ρ ^ j * (1 - ρ) ^ (P'.card - j) else 0)) j :=
          Finset.sum_powerset_apply_card (fun j : ℕ =>
            (if ¬ ((1 - δ) * m ≤ (j : ℝ) ∧ (j : ℝ) ≤ (1 + δ) * m) then
              ρ ^ j * (1 - ρ) ^ (P'.card - j) else 0))
      _ = _ := Finset.sum_congr rfl (fun j _ => nsmul_eq_mul _ _)
  have hchern := ACarmichael.chernoff_binomial_tail P'.card m δ hm hmn hδ0 hδ1
  rw [← hρ] at hchern
  have hsum3 : ∑ j ∈ Finset.range (P'.card + 1), (P'.card.choose j : ℝ) *
        (if ¬ ((1 - δ) * m ≤ (j : ℝ) ∧ (j : ℝ) ≤ (1 + δ) * m) then
          ρ ^ j * (1 - ρ) ^ (P'.card - j) else 0) ≤ 2 * Real.exp (-(δ ^ 2 * m / 3)) := by
    refine le_trans (le_of_eq ?_) hchern
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hiff : (¬ ((1 - δ) * m ≤ (j : ℝ) ∧ (j : ℝ) ≤ (1 + δ) * m)) ↔
        δ * m < |(j : ℝ) - m| := by
      rw [lt_abs]
      constructor
      · intro hn
        by_contra hcon
        push_neg at hcon
        apply hn
        constructor <;> first | linarith [hcon.1, hcon.2] | nlinarith [hcon.1, hcon.2]
      · rintro (h1 | h1) ⟨h2, h3⟩ <;> first | linarith | nlinarith
    by_cases hj : δ * m < |(j : ℝ) - m|
    · rw [if_pos (hiff.mpr hj), if_pos hj]
      ring
    · rw [if_neg (fun hh => hj (hiff.mp hh)), if_neg hj]
      ring
  have h2e : 2 * Real.exp (-(δ ^ 2 * m / 3)) ≤ 1 / (4 * (M : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    first | linarith [Real.exp_pos (-(δ ^ 2 * m / 3))] | nlinarith [Real.exp_pos (-(δ ^ 2 * m / 3))]
  have hsumtot : subsetProductProb P' qs ρ M g ≤
      ρ ^ ((1 - δ) * (m : ℝ)) * (1 / 2 : ℝ) ^ k * ((((P'.powerset ×ˢ
        (Finset.univ : Finset (Fin k)).powerset).filter
        (fun BK : Finset ℕ × Finset (Fin k) =>
          ((((∏ p ∈ BK.1, p) * ∏ j ∈ BK.2, qs j : ℕ)) : ZMod M) = (g : ZMod M) ∧
          (1 - δ) * m ≤ (BK.1.card : ℝ) ∧ (BK.1.card : ℝ) ≤ (1 + δ) * m)).card : ℕ) : ℝ) +
      2 * Real.exp (-(δ ^ 2 * m / 3)) := by
    refine hsplit.trans ?_
    simp only [Finset.sum_add_distrib]
    rw [hsum1, hsum2]
    linarith
  have hkey : 1 / (2 * (M : ℝ)) ≤ ρ ^ ((1 - δ) * (m : ℝ)) * (1 / 2 : ℝ) ^ k *
      ((((P'.powerset ×ˢ (Finset.univ : Finset (Fin k)).powerset).filter
        (fun BK : Finset ℕ × Finset (Fin k) =>
          ((((∏ p ∈ BK.1, p) * ∏ j ∈ BK.2, qs j : ℕ)) : ZMod M) = (g : ZMod M) ∧
          (1 - δ) * m ≤ (BK.1.card : ℝ) ∧ (BK.1.card : ℝ) ≤ (1 + δ) * m)).card : ℕ) : ℝ) := by
    have h3 : 3 / (4 * (M : ℝ)) - 1 / (4 * (M : ℝ)) = 1 / (2 * (M : ℝ)) := by
      field_simp; ring
    linarith
  have hinv : ((P'.card : ℝ) / m) ^ ((1 - δ) * (m : ℝ)) = (ρ ^ ((1 - δ) * (m : ℝ)))⁻¹ := by
    rw [hρ, ← inv_div, Real.inv_rpow (div_pos hmR hnR).le]
  rw [hinv]
  have h2k : (2 : ℝ) ^ k = ((1 / 2 : ℝ) ^ k)⁻¹ := by
    rw [one_div, inv_pow, inv_inv]
  rw [h2k]
  have hρs' := hρs.ne'
  have hh0' := hh0.ne'
  have hM' := hMR.ne'
  have : ((1 / 2 : ℝ) ^ k)⁻¹ / (2 * (M : ℝ)) * (ρ ^ ((1 - δ) * (m : ℝ)))⁻¹ =
      1 / (2 * (M : ℝ)) / (ρ ^ ((1 - δ) * (m : ℝ)) * (1 / 2 : ℝ) ^ k) := by
    field_simp
  rw [this, div_le_iff₀ (mul_pos hρs hh0)]
  linarith [hkey]

end ABCarmichael

open ABCarmichael

theorem _root_.P2MRelease.sol_ABCarmichael_p186cp_count (P' : Finset ℕ) {k : ℕ} (qs : Fin k → ℕ) (m : ℕ) (hm : 0 < m)
    (hmn : m ≤ P'.card) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (M : ℕ) (hM : 0 < M) (g : ℤ)
    (hprob : 3 / (4 * (M : ℝ)) ≤ subsetProductProb P' qs ((m : ℝ) / P'.card) M g)
    (hch : 8 * (M : ℝ) * Real.exp (-(δ ^ 2 * m / 3)) ≤ 1) :
    (2 : ℝ) ^ k / (2 * M) * ((P'.card : ℝ) / m) ^ ((1 - δ) * m) ≤
      ((((P'.powerset ×ˢ (Finset.univ : Finset (Fin k)).powerset).filter
        (fun BK : Finset ℕ × Finset (Fin k) =>
          ((((∏ p ∈ BK.1, p) * ∏ j ∈ BK.2, qs j : ℕ)) : ZMod M) = (g : ZMod M) ∧
          (1 - δ) * m ≤ (BK.1.card : ℝ) ∧ (BK.1.card : ℝ) ≤ (1 + δ) * m)).card : ℕ) : ℝ) :=
  p186_count P' qs m hm hmn δ hδ0 hδ1 M hM g hprob hch
