/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ACarmichael.fourier_subset_count`, Prove2Me theorem 8b162be4-dbd2-5b89-855e-1ea0eaaee970
  https://prove2.me/theorems/8b162be4-dbd2-5b89-855e-1ea0eaaee970
Submission e20f9e51-ec52-419e-8840-46f467fb417d by vincentmele,
  submitted 2026-12-22 15:19 UTC, accepted 2026-12-22 15:46 UTC.
Statement by vincentmele, published 2026-12-22 15:15 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-22 15:46 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ACarmichael_fourier_subset_count`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Theorems.Thm_ACarmichael_chernoff_binomial_tail
import Theorems.Thm_ACarmichael_fourier_subset_prob
open Real Filter
open scoped Topology

theorem _root_.P2MRelease.sol_ACarmichael_fourier_subset_count {G ι κ : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (I : Finset ι) (J : Finset κ) (g : ι → G) (h : κ → G) (m : ℕ) (c δ : ℝ)
    (hm : 0 < m) (h2m : 2 * m ≤ I.card) (hc : 0 < c) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hbig : 8 * (Fintype.card G : ℝ) ≤ Real.exp (c * m / 2))
    (hchern : 8 * (Fintype.card G : ℝ) * Real.exp (-(δ ^ 2 * m / 3)) ≤ 1)
    (T : Finset (G →* ℂ))
    (hT : ∑ χ ∈ T, ∏ j ∈ J, ‖(1 + χ (h j)) / 2‖ ≤ 1 / 8)
    (hchar : ∀ χ : G →* ℂ, χ ≠ 1 →
      χ ∈ T ∨ c * I.card ≤ ∑ i ∈ I, (1 - (χ (g i)).re)) :
    2 ^ J.card * ((I.card : ℝ) / m) ^ ((1 - δ) * m) / (2 * (Fintype.card G : ℝ)) ≤
      (((I.powerset ×ˢ J.powerset).filter (fun BK : Finset ι × Finset κ =>
        (∏ i ∈ BK.1, g i) * (∏ j ∈ BK.2, h j) = 1 ∧
        (1 - δ) * m ≤ (BK.1.card : ℝ) ∧ (BK.1.card : ℝ) ≤ (1 + δ) * m)).card : ℝ) := by
  classical
  have hn0 : 0 < I.card := by omega
  have hnR : (0 : ℝ) < I.card := by exact_mod_cast hn0
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have h2mR : 2 * (m : ℝ) ≤ I.card := by exact_mod_cast h2m
  set n := I.card with hn
  set ρ : ℝ := (m : ℝ) / n with hρ
  have hρpos : 0 < ρ := by positivity
  have hρle : ρ ≤ 1 / 2 := by
    rw [hρ, div_le_iff₀ hnR]; linarith
  have hρ1 : ρ ≤ 1 := by linarith
  have h1ρ : 0 ≤ 1 - ρ := by linarith
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have hprob := ACarmichael.fourier_subset_prob I J g h m c hm h2m hc hbig T hT hchar
  have hch := ACarmichael.chernoff_binomial_tail n m δ hm (by omega) hδ0 hδ1
  -- weights
  set wt : Finset ι × Finset κ → ℝ := fun BK =>
    ρ ^ BK.1.card * (1 - ρ) ^ (n - BK.1.card) * (1 / 2 : ℝ) ^ J.card with hwt
  have hwt0 : ∀ BK, 0 ≤ wt BK := fun BK => by
    simp only [hwt]; positivity
  set S := I.powerset ×ˢ J.powerset with hS
  set rng : Finset ι × Finset κ → Prop := fun BK =>
    (1 - δ) * m ≤ (BK.1.card : ℝ) ∧ (BK.1.card : ℝ) ≤ (1 + δ) * m with hrng
  set Gd := S.filter (fun BK : Finset ι × Finset κ =>
        (∏ i ∈ BK.1, g i) * (∏ j ∈ BK.2, h j) = 1 ∧
        (1 - δ) * m ≤ (BK.1.card : ℝ) ∧ (BK.1.card : ℝ) ≤ (1 + δ) * m) with hGd
  -- S_all as a sum over S
  have hSall : ∑ B ∈ I.powerset, ∑ K ∈ J.powerset,
        (if (∏ i ∈ B, g i) * (∏ j ∈ K, h j) = 1 then
          ((m : ℝ) / I.card) ^ B.card * (1 - (m : ℝ) / I.card) ^ (I.card - B.card)
            * (1 / 2 : ℝ) ^ J.card
         else 0) =
      ∑ BK ∈ S, (if (∏ i ∈ BK.1, g i) * (∏ j ∈ BK.2, h j) = 1 then wt BK else 0) := by
    rw [hS, Finset.sum_product]
  -- split
  have key : ∀ (P1 R : Prop) [Decidable P1] [Decidable R] (w : ℝ), 0 ≤ w →
      (if P1 then w else 0) ≤ (if P1 ∧ R then w else 0) + (if ¬ R then w else 0) := by
    intro P1 R _ _ w hw
    by_cases h1 : P1 <;> by_cases h2 : R <;> simp [h1, h2, hw]
  have hsplit : ∑ BK ∈ S, (if (∏ i ∈ BK.1, g i) * (∏ j ∈ BK.2, h j) = 1 then wt BK else 0) ≤
      ∑ BK ∈ Gd, wt BK + ∑ BK ∈ S, (if ¬ ((1 - δ) * m ≤ (BK.1.card : ℝ) ∧
        (BK.1.card : ℝ) ≤ (1 + δ) * m) then wt BK else 0) := by
    rw [hGd, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro BK _
    exact key _ _ _ (hwt0 BK)
  -- bad sum
  set F : ℕ → ℝ := fun j => ρ ^ j * (1 - ρ) ^ (n - j) with hF
  have hF0 : ∀ j, 0 ≤ F j := fun j => by simp only [hF]; positivity
  have hbadeq : ∑ BK ∈ S, (if ¬ ((1 - δ) * m ≤ (BK.1.card : ℝ) ∧
        (BK.1.card : ℝ) ≤ (1 + δ) * m) then wt BK else 0) =
      ∑ B ∈ I.powerset, (if ¬ ((1 - δ) * m ≤ (B.card : ℝ) ∧
        (B.card : ℝ) ≤ (1 + δ) * m) then F B.card else 0) := by
    rw [hS, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro B _
    by_cases hB : ((1 - δ) * m ≤ (B.card : ℝ) ∧ (B.card : ℝ) ≤ (1 + δ) * m)
    · have hB' : ¬ ¬ ((1 - δ) * m ≤ (B.card : ℝ) ∧ (B.card : ℝ) ≤ (1 + δ) * m) := not_not.mpr hB
      simp only [if_neg hB', Finset.sum_const_zero]
    · have hB' : ¬ ((1 - δ) * m ≤ (B.card : ℝ) ∧ (B.card : ℝ) ≤ (1 + δ) * m) := hB
      simp only [if_pos hB', hwt, hF]
      rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
      have h2k : (2 : ℝ) ^ J.card * (1 / 2 : ℝ) ^ J.card = 1 := by rw [← mul_pow]; norm_num
      push_cast
      linear_combination (ρ ^ B.card * (1 - ρ) ^ (n - B.card)) * h2k
  have hbad : ∑ BK ∈ S, (if ¬ ((1 - δ) * m ≤ (BK.1.card : ℝ) ∧
        (BK.1.card : ℝ) ≤ (1 + δ) * m) then wt BK else 0) ≤ 2 * Real.exp (-(δ ^ 2 * m / 3)) := by
    rw [hbadeq]
    have := Finset.sum_powerset_apply_card (x := I) (fun j : ℕ =>
      if ¬ ((1 - δ) * m ≤ (j : ℝ) ∧ (j : ℝ) ≤ (1 + δ) * m) then F j else 0)
    rw [this]
    rw [← hρ] at hch
    refine le_trans ?_ hch
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro j _
    by_cases hj2 : ¬ ((1 - δ) * m ≤ (j : ℝ) ∧ (j : ℝ) ≤ (1 + δ) * m)
    · have hj : δ * m < |(j : ℝ) - m| := by
        rw [lt_abs]
        rw [not_and_or] at hj2
        rcases hj2 with h | h
        · right; push_neg at h; nlinarith
        · left; push_neg at h; nlinarith
      rw [if_pos hj2, if_pos hj, nsmul_eq_mul]
      exact le_of_eq (by simp only [hF]; ring)
    · rw [if_neg hj2, nsmul_zero]
      split_ifs
      · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hρpos.le _)) (pow_nonneg h1ρ _)
      · exact le_refl 0
  -- Chernoff bound
  have hchern' : 2 * Real.exp (-(δ ^ 2 * m / 3)) ≤ 1 / (4 * (Fintype.card G : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [hchern]
  -- good sum lower bound
  have hgood : 1 / (2 * (Fintype.card G : ℝ)) ≤ ∑ BK ∈ Gd, wt BK := by
    have h3 : 3 / (4 * (Fintype.card G : ℝ)) = 1 / (2 * (Fintype.card G : ℝ)) + 1 / (4 * (Fintype.card G : ℝ)) := by
      field_simp; ring
    rw [hSall] at hprob
    linarith
  -- each good weight is bounded
  have hwle : ∀ BK ∈ Gd, wt BK ≤ ρ ^ ((1 - δ) * (m : ℝ)) * (1 / 2 : ℝ) ^ J.card := by
    intro BK hBK
    rw [hGd, Finset.mem_filter] at hBK
    have hlow := hBK.2.2.1
    have h1 : ρ ^ BK.1.card ≤ ρ ^ ((1 - δ) * (m : ℝ)) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hρpos hρ1 hlow
    have h2 : (1 - ρ) ^ (n - BK.1.card) ≤ 1 := pow_le_one₀ h1ρ (by linarith)
    simp only [hwt]
    have hh : 0 ≤ (1 / 2 : ℝ) ^ J.card := by positivity
    have : ρ ^ BK.1.card * (1 - ρ) ^ (n - BK.1.card) ≤ ρ ^ ((1 - δ) * (m : ℝ)) := by
      calc ρ ^ BK.1.card * (1 - ρ) ^ (n - BK.1.card) ≤ ρ ^ BK.1.card * 1 :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ _ := by rw [mul_one]; exact h1
    exact mul_le_mul_of_nonneg_right this hh
  have hsum_le : ∑ BK ∈ Gd, wt BK ≤ (Gd.card : ℝ) * (ρ ^ ((1 - δ) * (m : ℝ)) * (1 / 2 : ℝ) ^ J.card) := by
    calc ∑ BK ∈ Gd, wt BK ≤ ∑ BK ∈ Gd, (ρ ^ ((1 - δ) * (m : ℝ)) * (1 / 2 : ℝ) ^ J.card) :=
          Finset.sum_le_sum hwle
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  -- conclude
  have hρrp : 0 < ρ ^ ((1 - δ) * (m : ℝ)) := Real.rpow_pos_of_pos hρpos _
  have hρinv : ((I.card : ℝ) / m) ^ ((1 - δ) * (m : ℝ)) = (ρ ^ ((1 - δ) * (m : ℝ)))⁻¹ := by
    rw [hρ, ← Real.inv_rpow (by positivity), inv_div]
  rw [hρinv]
  have hpos2 : 0 < ρ ^ ((1 - δ) * (m : ℝ)) * (1 / 2 : ℝ) ^ J.card := by positivity
  have hfinal : 1 / (2 * (Fintype.card G : ℝ)) ≤ (Gd.card : ℝ) * (ρ ^ ((1 - δ) * (m : ℝ)) * (1 / 2 : ℝ) ^ J.card) :=
    hgood.trans hsum_le
  have e1 : (2 : ℝ) ^ J.card * (ρ ^ ((1 - δ) * (m : ℝ)))⁻¹ / (2 * (Fintype.card G : ℝ)) =
      1 / (2 * (Fintype.card G : ℝ)) / (ρ ^ ((1 - δ) * (m : ℝ)) * (1 / 2 : ℝ) ^ J.card) := by
    field_simp
    rw [← mul_pow]; norm_num
  rw [e1, div_le_iff₀ hpos2]
  exact hfinal
