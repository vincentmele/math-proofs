/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichael.h_weight_lemma`, Prove2Me theorem 6818b84a-23c6-536b-bbab-a1eb92f1c873
  https://prove2.me/theorems/6818b84a-23c6-536b-bbab-a1eb92f1c873
Submission 5899a1ba-aba8-4416-a000-9807b9f3edc9 by vincentmele,
  submitted 2026-12-23 06:17 UTC, accepted 2026-12-23 06:18 UTC.
Statement by vincentmele, published 2026-12-22 20:41 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 06:18 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichael_h_weight_lemma`;
  40 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Theorems.Thm_ABCarmichael_phi_reciprocal_mean
open Real Filter
open scoped Topology

namespace ABCarmichael
namespace P186H


private lemma abel_range (a B : ℕ → ℝ) (L : ℕ) :
    ∑ i ∈ Finset.range (L + 1), a i * (B (i + 1) - B i)
      = a L * B (L + 1) - a 0 * B 0 - ∑ i ∈ Finset.range L, (a (i + 1) - a i) * B (i + 1) := by
  induction L with
  | zero =>
    simp
    ring
  | succ L ih =>
    have := ih
    simp only [Finset.sum_range_succ] at this ⊢
    linarith

private lemma abs_sub' (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  have := abs_add_le a (-b)
  simpa [sub_eq_add_neg, abs_neg] using this

private lemma var_sum (z : ℝ → ℝ) (s : Set ℝ) (hbv : BoundedVariationOn z s) (u : ℕ → ℝ)
    (hu : Monotone u) (L : ℕ) (hs : ∀ i ≤ L, u i ∈ s) :
    ∑ i ∈ Finset.range L, |z (u (i + 1)) - z (u i)| ≤ (eVariationOn z s).toReal := by
  have h1 := eVariationOn.sum_le_of_monotoneOn_Icc (f := z) (s := s) (m := 0) (n := L) (u := u)
    (hu.monotoneOn _) (fun i hi => hs i hi.2)
  have h2 : ∑ i ∈ Finset.Ico 0 L, edist (z (u (i + 1))) (z (u i))
      = ENNReal.ofReal (∑ i ∈ Finset.range L, |z (u (i + 1)) - z (u i)|) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg _), Finset.range_eq_Ico]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [edist_dist, Real.dist_eq]
  rw [h2] at h1
  exact (ENNReal.ofReal_le_iff_le_toReal hbv).1 h1

private lemma var_cells (z : ℝ → ℝ) (s : Set ℝ) (hbv : BoundedVariationOn z s) (I : ℕ → ℝ)
    (hI : Monotone I) (L : ℕ) (hs : Set.Icc (I 0) (I L) ⊆ s) :
    ∑ i ∈ Finset.range L, (eVariationOn z (Set.Icc (I i) (I (i + 1)))).toReal
      ≤ (eVariationOn z s).toReal := by
  have h1 := eVariationOn.sum' z hI (n := L)
  have h2 : eVariationOn z (Set.Icc (I 0) (I L)) ≤ eVariationOn z s := eVariationOn.mono z hs
  have h3 : ∑ i ∈ Finset.range L, eVariationOn z (Set.Icc (I i) (I (i + 1))) ≠ ⊤ := by
    rw [h1]; exact ne_top_of_le_ne_top hbv h2
  have h4 := (ENNReal.sum_ne_top).1 h3
  rw [← ENNReal.toReal_sum (fun i hi => h4 i hi)]
  exact ENNReal.toReal_mono hbv (h1.le.trans h2)

private lemma cell_err (z : ℝ → ℝ) (U a b : ℝ) (hU : 1 ≤ U) (hUa : U ≤ a) (hab : a ≤ b)
    (hb1 : b - a ≤ 1) (hc : ContinuousOn z (Set.Icc a b))
    (hbv : BoundedVariationOn z (Set.Icc a b)) :
    |(∫ t in a..b, z t / t) - z b * (Real.log b - Real.log a)|
      ≤ (eVariationOn z (Set.Icc a b)).toReal / U := by
  have ha : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hne : ∀ t ∈ Set.Icc a b, t ≠ 0 := fun t ht => (lt_of_lt_of_le ha ht.1).ne'
  have hint1 : IntervalIntegrable (fun t => z t / t) MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact hc.div continuousOn_id hne
  have hint2 : IntervalIntegrable (fun t => z b / t) MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact continuousOn_const.div continuousOn_id hne
  have h1 : ∫ t in a..b, z b / t = z b * (Real.log b - Real.log a) := by
    have : ∫ t in a..b, z b / t = z b * ∫ t in a..b, t⁻¹ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun t _ => ?_)
      simp [div_eq_mul_inv]
    rw [this, integral_inv_of_pos ha hb0, Real.log_div hb0.ne' ha.ne']
  have h2 : (∫ t in a..b, z t / t) - z b * (Real.log b - Real.log a)
      = ∫ t in a..b, (z t / t - z b / t) := by
    rw [intervalIntegral.integral_sub hint1 hint2, h1]
  rw [h2]
  have hv0 : 0 ≤ (eVariationOn z (Set.Icc a b)).toReal := ENNReal.toReal_nonneg
  have hbound : ∀ t ∈ Set.uIoc a b, ‖z t / t - z b / t‖
      ≤ (eVariationOn z (Set.Icc a b)).toReal / U := by
    intro t ht
    rw [Set.uIoc_of_le hab] at ht
    have htc : t ∈ Set.Icc a b := ⟨ht.1.le, ht.2⟩
    have hbc : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
    have hd := hbv.dist_le htc hbc
    rw [Real.dist_eq] at hd
    have htpos : 0 < t := lt_of_lt_of_le ha ht.1.le
    have htU : U ≤ t := le_trans hUa ht.1.le
    rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos htpos]
    calc |z t - z b| / t ≤ (eVariationOn z (Set.Icc a b)).toReal / t :=
          div_le_div_of_nonneg_right hd htpos.le
      _ ≤ (eVariationOn z (Set.Icc a b)).toReal / U :=
          div_le_div_of_nonneg_left hv0 (by linarith) htU
  have := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_eq_abs] at this
  refine this.trans ?_
  rw [abs_of_nonneg (by linarith : 0 ≤ b - a)]
  have hv : 0 ≤ (eVariationOn z (Set.Icc a b)).toReal / U := div_nonneg hv0 (by linarith)
  nlinarith

private lemma tail_err (z : ℝ → ℝ) (U U' a b M : ℝ) (hU : 1 ≤ U) (hUa : U ≤ a) (hab : a ≤ b)
    (hbU : b ≤ U') (hb1 : b - a ≤ 1) (hM : ∀ t ∈ Set.Icc U U', |z t| ≤ M) :
    |∫ t in a..b, z t / t| ≤ M / U := by
  have ha : 0 < a := by linarith
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM a ⟨hUa, by linarith⟩)
  have hbound : ∀ t ∈ Set.uIoc a b, ‖z t / t‖ ≤ M / U := by
    intro t ht
    rw [Set.uIoc_of_le hab] at ht
    have htpos : 0 < t := lt_of_lt_of_le ha ht.1.le
    have htU : U ≤ t := le_trans hUa ht.1.le
    have hzt := hM t ⟨htU, le_trans ht.2 hbU⟩
    rw [Real.norm_eq_abs, abs_div, abs_of_pos htpos]
    calc |z t| / t ≤ M / t := div_le_div_of_nonneg_right hzt htpos.le
      _ ≤ M / U := div_le_div_of_nonneg_left hM0 (by linarith) htU
  have := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_eq_abs] at this
  refine this.trans ?_
  rw [abs_of_nonneg (by linarith : 0 ≤ b - a)]
  have hv : 0 ≤ M / U := div_nonneg hM0 (by linarith)
  nlinarith

private lemma partial_summation (h : ℕ → ℝ) (κ γ C : ℝ)
    (hb : ∀ t : ℝ, 1 ≤ t → |(∑ d ∈ Finset.Icc 1 ⌊t⌋₊, h d) - (κ * Real.log t + γ)|
      ≤ C * t ^ (-(1 : ℝ) / 3)) :
    ∃ C' : ℝ, ∀ U U' : ℝ, 1 ≤ U → U < U' → ∀ z : ℝ → ℝ, ContinuousOn z (Set.Icc U U') →
      BoundedVariationOn z (Set.Icc U U') →
      |(∑ n ∈ (Finset.Icc 1 ⌊U'⌋₊).filter (fun n : ℕ => U < n), z n * h n) -
          κ * ∫ t in U..U', z t / t| ≤
        C' * (sSup ((fun t => |z t|) '' Set.Icc U U') +
          (eVariationOn z (Set.Icc U U')).toReal) * U ^ (-(1 : ℝ) / 3) := by
  have hC : 0 ≤ C := by
    have := le_trans (abs_nonneg _) (hb 1 le_rfl)
    simpa using this
  refine ⟨4 * C + 3 * |κ|, ?_⟩
  intro U U' hU hUU' z hzc hzbv
  set M := sSup ((fun t => |z t|) '' Set.Icc U U') with hMdef
  set V := (eVariationOn z (Set.Icc U U')).toReal with hVdef
  have hbdd : BddAbove ((fun t => |z t|) '' Set.Icc U U') :=
    isCompact_Icc.bddAbove_image hzc.abs
  have hM : ∀ t ∈ Set.Icc U U', |z t| ≤ M := fun t ht => by
    rw [hMdef]; exact le_csSup hbdd ⟨t, ht, rfl⟩
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM U ⟨le_rfl, hUU'.le⟩)
  have hV0 : 0 ≤ V := by rw [hVdef]; exact ENNReal.toReal_nonneg
  have hU0 : 0 < U := by linarith
  set Q := U ^ (-(1 : ℝ) / 3) with hQdef
  have hQ0 : 0 ≤ Q := Real.rpow_nonneg hU0.le _
  have hUinv : 1 / U ≤ Q := by
    have h1 : U ^ (-(1 : ℝ)) ≤ U ^ (-(1 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_le hU (by norm_num)
    rw [Real.rpow_neg hU0.le, Real.rpow_one] at h1
    simpa [one_div] using h1
  have hm1 : 1 ≤ ⌊U⌋₊ := Nat.le_floor (by simpa using hU)
  have hmU : (⌊U⌋₊ : ℝ) ≤ U := Nat.floor_le hU0.le
  have hUm : U < ⌊U⌋₊ + 1 := Nat.lt_floor_add_one U
  have hNU' : (⌊U'⌋₊ : ℝ) ≤ U' := Nat.floor_le (by linarith)
  have hU'N : U' < ⌊U'⌋₊ + 1 := Nat.lt_floor_add_one U'
  set m := ⌊U⌋₊ with hm
  set N := ⌊U'⌋₊ with hN
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hm0 : (0 : ℝ) < m := by linarith
  have hm_ge : U / 2 ≤ m := by linarith
  have hmQ : (m : ℝ) ^ (-(1 : ℝ) / 3) ≤ 2 * Q := by
    have h1 : (m : ℝ) ^ (-(1 : ℝ) / 3) ≤ (U / 2) ^ (-(1 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hm_ge (by norm_num)
    rw [Real.div_rpow hU0.le (by norm_num : (0 : ℝ) ≤ 2)] at h1
    have h2 : (2 : ℝ) ^ (-(1 : ℝ)) ≤ (2 : ℝ) ^ (-(1 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rw [Real.rpow_neg_one, inv_eq_one_div] at h2
    have h3 : (0 : ℝ) < 2 ^ (-(1 : ℝ) / 3) := by positivity
    have : Q / 2 ^ (-(1 : ℝ) / 3) ≤ 2 * Q := by
      rw [div_le_iff₀ h3]; nlinarith [mul_le_mul_of_nonneg_left h2 hQ0]
    exact h1.trans this
  have hminv : 1 / (m : ℝ) ≤ 2 * Q := by
    have : 1 / (m : ℝ) ≤ 2 / U := by
      rw [div_le_div_iff₀ hm0 hU0]; linarith
    have h2 : 2 / U = 2 * (1 / U) := by ring
    rw [h2] at this; linarith
  by_cases hNm : N ≤ m
  · -- no integer in (U, U']
    have hempty : (Finset.Icc 1 N).filter (fun n : ℕ => U < n) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro n hn hlt
      rw [Finset.mem_Icc] at hn
      have : (n : ℝ) ≤ m := by exact_mod_cast hn.2.trans hNm
      linarith
    rw [hempty, Finset.sum_empty, zero_sub, abs_neg, abs_mul]
    have hNmR : (N : ℝ) ≤ m := by exact_mod_cast hNm
    have htail := tail_err z U U' U U' M hU le_rfl hUU'.le le_rfl (by linarith) hM
    have h1 : |∫ t in U..U', z t / t| ≤ M * Q := by
      calc _ ≤ M / U := htail
        _ = M * (1 / U) := by ring
        _ ≤ M * Q := mul_le_mul_of_nonneg_left hUinv hM0
    calc |κ| * |∫ t in U..U', z t / t| ≤ |κ| * (M * Q) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ ≤ (4 * C + 3 * |κ|) * (M + V) * Q := by
          have : 0 ≤ 4 * C * (M + V) * Q + 2 * |κ| * M * Q + 3 * |κ| * V * Q := by positivity
          nlinarith [this]
  · -- general case
    push_neg at hNm
    obtain ⟨L', hL'⟩ : ∃ L', N = m + 1 + L' := ⟨N - m - 1, by omega⟩
    -- reindex the sum
    have hfilter : (Finset.Icc 1 N).filter (fun n : ℕ => U < n) = Finset.Ico (m + 1) (N + 1) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨_, h2⟩, h3⟩
        have : m < n := by
          by_contra hcon
          push_neg at hcon
          have : (n : ℝ) ≤ m := by exact_mod_cast hcon
          linarith
        omega
      · rintro ⟨h1, h2⟩
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        have : ((m + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast h1
        push_cast at this
        linarith
    set a : ℕ → ℝ := fun i => z ((m + 1 + i : ℕ) : ℝ) with ha
    set H : ℕ → ℝ := fun n => ∑ d ∈ Finset.Icc 1 n, h d with hH
    set A : ℕ → ℝ := fun n => κ * Real.log (n : ℝ) + γ with hA
    set R : ℕ → ℝ := fun n => H n - A n with hR
    have hsum : (∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => U < n), z n * h n)
        = ∑ i ∈ Finset.range (L' + 1), a i * (h (m + 1 + i)) := by
      rw [hfilter, Finset.sum_Ico_eq_sum_range]
      have : N + 1 - (m + 1) = L' + 1 := by omega
      rw [this]
    have hh : ∀ n : ℕ, h (n + 1) = H (n + 1) - H n := by
      intro n
      simp only [hH]
      rw [Finset.sum_Icc_succ_top (show 1 ≤ n + 1 by omega)]
      ring
    have hsplit : ∀ i : ℕ, h (m + 1 + i) = (A (m + (i + 1)) - A (m + i)) + (R (m + (i + 1)) - R (m + i)) := by
      intro i
      have e1 : m + 1 + i = (m + i) + 1 := by omega
      have e2 : m + (i + 1) = (m + i) + 1 := by omega
      rw [e1, e2, hh]
      simp only [hR]
      ring
    have hS : (∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => U < n), z n * h n)
        = (∑ i ∈ Finset.range (L' + 1), a i * (A (m + (i + 1)) - A (m + i)))
          + (∑ i ∈ Finset.range (L' + 1), a i * (R (m + (i + 1)) - R (m + i))) := by
      rw [hsum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hsplit i]; ring
    -- bounds on a
    have hmem : ∀ i, i ≤ L' → ((m + 1 + i : ℕ) : ℝ) ∈ Set.Icc U U' := by
      intro i hi
      constructor
      · have : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 + i : ℕ) : ℝ) := Nat.cast_le.2 (by omega)
        push_cast at this ⊢; linarith
      · have : ((m + 1 + i : ℕ) : ℝ) ≤ N := Nat.cast_le.2 (by omega)
        linarith
    have haM : ∀ i, i ≤ L' → |a i| ≤ M := fun i hi => hM _ (hmem i hi)
    -- bound on R
    have hRb : ∀ j : ℕ, |R (m + j)| ≤ 2 * C * Q := by
      intro j
      have hj : (1 : ℝ) ≤ ((m + j : ℕ) : ℝ) := by
        have : 1 ≤ m + j := by omega
        exact_mod_cast this
      have := hb ((m + j : ℕ) : ℝ) hj
      rw [Nat.floor_natCast] at this
      have h2 : ((m + j : ℕ) : ℝ) ^ (-(1 : ℝ) / 3) ≤ (m : ℝ) ^ (-(1 : ℝ) / 3) :=
        Real.rpow_le_rpow_of_nonpos hm0 (Nat.cast_le.2 (by omega)) (by norm_num)
      calc |R (m + j)| ≤ C * ((m + j : ℕ) : ℝ) ^ (-(1 : ℝ) / 3) := this
        _ ≤ C * (2 * Q) := mul_le_mul_of_nonneg_left (h2.trans hmQ) hC
        _ = 2 * C * Q := by ring
    -- R part
    have hRpart : |∑ i ∈ Finset.range (L' + 1), a i * (R (m + (i + 1)) - R (m + i))|
        ≤ 2 * C * Q * (2 * M + V) := by
      have habel := abel_range a (fun j => R (m + j)) L'
      try simp only at habel
      rw [habel]
      have hvar : ∑ i ∈ Finset.range L', |a (i + 1) - a i| ≤ V := by
        have := var_sum z (Set.Icc U U') hzbv (fun i => ((m + 1 + i : ℕ) : ℝ))
          (fun i j hij => Nat.cast_le.2 (by omega)) L' (fun i hi => hmem i hi)
        simpa [ha, hVdef] using this
      have hRb0 := hRb 0
      have hRbL := hRb (L' + 1)
      have hRb' : ∀ i, |R (m + (i + 1))| ≤ 2 * C * Q := fun i => hRb (i + 1)
      have haL := haM L' le_rfl
      have ha0 := haM 0 (Nat.zero_le _)
      have hsumb : |∑ i ∈ Finset.range L', (a (i + 1) - a i) * R (m + (i + 1))|
          ≤ 2 * C * Q * V := by
        calc _ ≤ ∑ i ∈ Finset.range L', |(a (i + 1) - a i) * R (m + (i + 1))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i ∈ Finset.range L', |a (i + 1) - a i| * (2 * C * Q) := by
              refine Finset.sum_le_sum (fun i _ => ?_)
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (hRb' i) (abs_nonneg _)
          _ = (∑ i ∈ Finset.range L', |a (i + 1) - a i|) * (2 * C * Q) := by
              rw [Finset.sum_mul]
          _ ≤ V * (2 * C * Q) :=
              mul_le_mul_of_nonneg_right hvar (by positivity)
          _ = 2 * C * Q * V := by ring
      have t1 : |a L' * R (m + (L' + 1))| ≤ M * (2 * C * Q) := by
        rw [abs_mul]; exact mul_le_mul haL hRbL (abs_nonneg _) hM0
      have t2 : |a 0 * R (m + 0)| ≤ M * (2 * C * Q) := by
        rw [abs_mul]; exact mul_le_mul ha0 hRb0 (abs_nonneg _) hM0
      have := abs_sub' (a L' * R (m + (L' + 1)) - a 0 * R (m + 0))
        (∑ i ∈ Finset.range L', (a (i + 1) - a i) * R (m + (i + 1)))
      have := abs_sub' (a L' * R (m + (L' + 1))) (a 0 * R (m + 0))
      nlinarith [abs_sub' (a L' * R (m + (L' + 1)) - a 0 * R (m + 0))
        (∑ i ∈ Finset.range L', (a (i + 1) - a i) * R (m + (i + 1))),
        abs_sub' (a L' * R (m + (L' + 1))) (a 0 * R (m + 0))]
    -- A part
    set ℓ : ℕ → ℝ := fun i => Real.log ((m : ℝ) + (i : ℝ)) with hℓ
    set I : ℕ → ℝ := fun i => max U ((m : ℝ) + i) with hIdef
    have hI0 : I 0 = U := by
      simp only [hIdef]
      apply max_eq_left
      simpa using hmU
    have hIpos : ∀ j : ℕ, 1 ≤ j → I j = (m : ℝ) + j := by
      intro j hj
      simp only [hIdef]
      apply max_eq_right
      have : (1 : ℝ) ≤ j := by exact_mod_cast hj
      linarith
    have hNcast : (N : ℝ) = (m : ℝ) + 1 + L' := by exact_mod_cast hL'
    have hIL : I (L' + 1) = N := by
      rw [hIpos (L' + 1) (by omega), hNcast, Nat.cast_add, Nat.cast_one]; ring
    have hImono : Monotone I := by
      intro i j hij
      simp only [hIdef]
      have h' : (i : ℝ) ≤ j := Nat.cast_le.2 hij
      exact max_le_max le_rfl (by linarith)
    have hIU : ∀ i, U ≤ I i := fun i => le_max_left _ _
    have hIle : ∀ i, i ≤ L' + 1 → I i ≤ N := by
      intro i hi
      rw [← hIL]; exact hImono hi
    have hNge : U ≤ N := by
      have : (m : ℝ) + 1 ≤ N := by rw [hNcast]; have : (0:ℝ) ≤ L' := Nat.cast_nonneg _; linarith
      linarith
    have hint : ∀ x y : ℝ, x ∈ Set.Icc U U' → y ∈ Set.Icc U U' →
        IntervalIntegrable (fun t => z t / t) MeasureTheory.volume x y := by
      intro x y hx hy
      apply ContinuousOn.intervalIntegrable
      refine ContinuousOn.mono ?_ (Set.uIcc_subset_Icc hx hy)
      exact hzc.div continuousOn_id (fun t ht => (lt_of_lt_of_le hU0 ht.1).ne')
    have hIin : ∀ i, i ≤ L' + 1 → I i ∈ Set.Icc U U' := fun i hi =>
      ⟨hIU i, (hIle i hi).trans hNU'⟩
    have hsplitint : (∫ t in U..U', z t / t) = (∫ t in U..N, z t / t) + ∫ t in (N : ℝ)..U', z t / t := by
      rw [intervalIntegral.integral_add_adjacent_intervals]
      · exact hint _ _ ⟨le_rfl, hUU'.le⟩ ⟨hNge, hNU'⟩
      · exact hint _ _ ⟨hNge, hNU'⟩ ⟨hUU'.le, le_rfl⟩
    have hcells : ∑ i ∈ Finset.range (L' + 1), ∫ t in I i..I (i + 1), z t / t
        = ∫ t in U..N, z t / t := by
      rw [intervalIntegral.sum_integral_adjacent_intervals (a := I) (n := L' + 1)
        (fun k hk => hint _ _ (hIin k (by omega)) (hIin (k + 1) (by omega))), hI0, hIL]
    have hzI : ∀ i, z (I (i + 1)) = a i := by
      intro i
      simp only [ha]
      rw [hIpos (i + 1) (by omega)]
      congr 1; push_cast; ring
    set SA' : ℝ := ∑ i ∈ Finset.range (L' + 1), a i * (Real.log (I (i + 1)) - Real.log (I i)) with hSA'
    have hcellerr : |(∫ t in U..N, z t / t) - SA'|
        ≤ V / U := by
      rw [← hcells, hSA', ← Finset.sum_sub_distrib]
      calc |∑ i ∈ Finset.range (L' + 1), ((∫ t in I i..I (i + 1), z t / t)
              - a i * (Real.log (I (i + 1)) - Real.log (I i)))|
          ≤ ∑ i ∈ Finset.range (L' + 1), |(∫ t in I i..I (i + 1), z t / t)
              - a i * (Real.log (I (i + 1)) - Real.log (I i))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range (L' + 1),
              (eVariationOn z (Set.Icc (I i) (I (i + 1)))).toReal / U := by
            refine Finset.sum_le_sum (fun i hi => ?_)
            have hi' : i ≤ L' := by simpa [Nat.lt_succ_iff] using hi
            have hsub : Set.Icc (I i) (I (i + 1)) ⊆ Set.Icc U U' :=
              Set.Icc_subset_Icc (hIU i) ((hIle (i + 1) (by omega)).trans hNU')
            have hmono := hImono (Nat.le_succ i)
            have hdiff : I (i + 1) - I i ≤ 1 := by
              rw [hIpos (i + 1) (by omega)]
              have : (m : ℝ) + i ≤ I i := le_max_right _ _
              push_cast; linarith
            have := cell_err z U (I i) (I (i + 1)) hU (hIU i) hmono hdiff
              (hzc.mono hsub) (hzbv.mono hsub)
            rw [hzI i] at this
            exact this
        _ = (∑ i ∈ Finset.range (L' + 1), (eVariationOn z (Set.Icc (I i) (I (i + 1)))).toReal) / U := by
            rw [Finset.sum_div]
        _ ≤ V / U := by
            apply div_le_div_of_nonneg_right _ hU0.le
            rw [hVdef]
            refine var_cells z (Set.Icc U U') hzbv I hImono (L' + 1) ?_
            rw [hI0]
            exact Set.Icc_subset_Icc le_rfl (by rw [hIL]; exact hNU')
    -- compare SA with SA'
    set SA0 : ℝ := ∑ i ∈ Finset.range (L' + 1), a i * (ℓ (i + 1) - ℓ i) with hSA0
    have hSA_eq : (∑ i ∈ Finset.range (L' + 1), a i * (A (m + (i + 1)) - A (m + i))) = κ * SA0 := by
      rw [hSA0, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [hA, hℓ, Nat.cast_add]
      ring
    have hdiff0 : SA0 - SA' = a 0 * (Real.log U - Real.log m) := by
      rw [hSA0, hSA', Finset.sum_range_succ' _ L', Finset.sum_range_succ' _ L']
      have hrest : ∑ i ∈ Finset.range L', a (i + 1) * (ℓ (i + 1 + 1) - ℓ (i + 1))
          = ∑ i ∈ Finset.range L', a (i + 1) * (Real.log (I (i + 1 + 1)) - Real.log (I (i + 1))) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [hIpos (i + 1 + 1) (by omega), hIpos (i + 1) (by omega)] <;> simp only [hℓ]
      have hℓ1 : ℓ (0 + 1) = Real.log (I (0 + 1)) := by
        rw [hIpos (0 + 1) (by omega)] <;> simp only [hℓ]
      have hℓ0 : ℓ 0 = Real.log m := by
        simp only [hℓ]; simp
      rw [hrest, hℓ1, hℓ0, hI0]
      ring
    have hlogUm : Real.log U - Real.log m ≤ 1 / m := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hU0 hm0)
      rw [Real.log_div hU0.ne' hm0.ne'] at h1
      have h2 : U / m - 1 ≤ 1 / m := by
        have e : U / m - 1 = (U - m) / m := by field_simp
        rw [e]
        exact div_le_div_of_nonneg_right (by linarith) hm0.le
      linarith
    have hlogUm0 : 0 ≤ Real.log U - Real.log m := by
      have := Real.log_le_log hm0 hmU
      linarith
    have hSA0err : |SA0 - SA'| ≤ M * (2 * Q) := by
      rw [hdiff0, abs_mul, abs_of_nonneg hlogUm0]
      have ha0 := haM 0 (Nat.zero_le _)
      calc |a 0| * (Real.log U - Real.log m) ≤ M * (1 / m) :=
            mul_le_mul ha0 hlogUm (by exact hlogUm0) hM0
        _ ≤ M * (2 * Q) := mul_le_mul_of_nonneg_left hminv hM0
    have htailI := tail_err z U U' N U' M hU hNge hNU' le_rfl (by linarith) hM
    have htail2 : |∫ t in (N : ℝ)..U', z t / t| ≤ M * Q := by
      calc _ ≤ M / U := htailI
        _ = M * (1 / U) := by ring
        _ ≤ M * Q := mul_le_mul_of_nonneg_left hUinv hM0
    have hcell2 : |(∫ t in U..N, z t / t) - SA'| ≤ V * Q := by
      calc _ ≤ V / U := hcellerr
        _ = V * (1 / U) := by ring
        _ ≤ V * Q := mul_le_mul_of_nonneg_left hUinv hV0
    -- assemble
    rw [hS, hsplitint]
    have hk : |κ * SA0 - κ * ((∫ t in U..N, z t / t) + ∫ t in (N : ℝ)..U', z t / t)|
        ≤ |κ| * (M * (2 * Q) + V * Q + M * Q) := by
      have e : κ * SA0 - κ * ((∫ t in U..N, z t / t) + ∫ t in (N : ℝ)..U', z t / t)
          = κ * ((SA0 - SA') + (SA' - ∫ t in U..N, z t / t) - ∫ t in (N : ℝ)..U', z t / t) := by ring
      rw [e, abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have b1 := abs_add_le (SA0 - SA') (SA' - ∫ t in U..N, z t / t)
      have b2 := abs_sub' ((SA0 - SA') + (SA' - ∫ t in U..N, z t / t)) (∫ t in (N : ℝ)..U', z t / t)
      have b3 : |SA' - ∫ t in U..N, z t / t| = |(∫ t in U..N, z t / t) - SA'| := abs_sub_comm _ _
      linarith
    have e2 : (∑ i ∈ Finset.range (L' + 1), a i * (A (m + (i + 1)) - A (m + i)))
        + (∑ i ∈ Finset.range (L' + 1), a i * (R (m + (i + 1)) - R (m + i)))
        - κ * ((∫ t in U..N, z t / t) + ∫ t in (N : ℝ)..U', z t / t)
        = (∑ i ∈ Finset.range (L' + 1), a i * (R (m + (i + 1)) - R (m + i)))
          + (κ * SA0 - κ * ((∫ t in U..N, z t / t) + ∫ t in (N : ℝ)..U', z t / t)) := by
      rw [hSA_eq]; ring
    rw [e2]
    refine (abs_add_le _ _).trans ?_
    have hfin : 0 ≤ 4 * C * (M + V) * Q + 2 * |κ| * M * Q + 3 * |κ| * V * Q := by positivity
    have g1 : 0 ≤ C * V * Q := by positivity
    have g2 : 0 ≤ |κ| * V * Q := by positivity
    have g3 : 0 ≤ |κ| * M * Q := by positivity
    have g4 : 0 ≤ C * M * Q := by positivity
    first
      | linarith [hRpart, hk, hfin, g1, g2, g3, g4]
      | nlinarith [hRpart, hk, hfin, g1, g2, g3, g4]


/-! ### basic facts on `hWeight` -/

private lemma hW_nonneg (c : ℕ) (a : ℤ) (k₁ : ℕ) (r : ℤ) (d : ℕ) : 0 ≤ hWeight c a k₁ r d := by
  unfold hWeight
  split_ifs
  · positivity
  · exact le_rfl

private lemma hW_le_one (c : ℕ) (a : ℤ) (k₁ : ℕ) (r : ℤ) (d : ℕ) : hWeight c a k₁ r d ≤ 1 := by
  unfold hWeight
  split_ifs
  · rcases Nat.eq_zero_or_pos (Nat.totient (Nat.lcm d k₁)) with h0 | h0
    · rw [h0]; simp
    · have : (1 : ℝ) ≤ (Nat.totient (Nat.lcm d k₁) : ℝ) := by exact_mod_cast h0
      rw [div_le_one (by linarith)]; exact this
  · norm_num

private lemma lcm_mul_cop (e d k : ℕ) (hd : 0 < d) (he : Nat.Coprime e k) :
    Nat.lcm (e * d) k = e * Nat.lcm d k := by
  have hg : Nat.gcd (e * d) k = Nat.gcd d k := Nat.Coprime.gcd_mul_left_cancel d he
  have h1 := Nat.gcd_mul_lcm (e * d) k
  have h2 := Nat.gcd_mul_lcm d k
  rw [hg] at h1
  have hpos : 0 < Nat.gcd d k := Nat.gcd_pos_of_pos_left _ hd
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc Nat.gcd d k * Nat.lcm (e * d) k = e * d * k := h1
    _ = e * (Nat.gcd d k * Nat.lcm d k) := by rw [h2]; ring
    _ = Nat.gcd d k * (e * Nat.lcm d k) := by ring

private lemma prime_aux (c : ℤ) (a : ℤ) (ha : a ≠ 0) (hca : IsCoprime c a) (p : ℕ) (hp : p.Prime)
    (hpa : |a| < (p : ℤ)) (q : ℕ) (hq : q.Prime) (h1 : (q : ℤ) ∣ c * p - a) :
    ¬ (q : ℤ) ∣ a ∧ ¬ (q : ℤ) ∣ c := by
  have hqz : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hunit : (q : ℤ) ∣ c → (q : ℤ) ∣ a → False := fun hc ha' =>
    hqz.not_unit (hca.isUnit_of_dvd' hc ha')
  constructor
  · intro hqa
    have h2 : (q : ℤ) ∣ c * p := by
      have : c * p = (c * p - a) + a := by ring
      rw [this]; exact dvd_add h1 hqa
    rcases hqz.dvd_or_dvd h2 with hc | hpp
    · exact hunit hc hqa
    · have hqp : q ∣ p := Int.natCast_dvd_natCast.1 hpp
      have : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).1 hqp
      subst this
      have hle : (q : ℤ) ≤ |a| := Int.le_of_dvd (abs_pos.2 ha) ((dvd_abs _ _).2 hqa)
      omega
  · intro hqc
    apply hunit hqc
    have h2 : (q : ℤ) ∣ c * p := Dvd.dvd.mul_right hqc _
    have : a = c * p - (c * p - a) := by ring
    rw [this]; exact dvd_sub h2 h1

private lemma dvd_lcm_int (d k : ℕ) (z : ℤ) :
    ((Nat.lcm d k : ℕ) : ℤ) ∣ z ↔ (d : ℤ) ∣ z ∧ (k : ℤ) ∣ z := by
  rw [Int.natCast_dvd, Int.natCast_dvd, Int.natCast_dvd, Nat.lcm_dvd_iff]

/-! ### part (c) -/

private lemma part_c (c : ℕ) (a : ℤ) (k₁ : ℕ) (hk₁ : 1 ≤ k₁) (r : ℤ) (d : ℕ) (hd : 1 ≤ d) (ℓ : ℕ)
    (hℓ : ℓ.Prime) (hnd : ¬ ℓ ∣ ((c : ℤ) * a).natAbs * k₁) :
    hWeight c a k₁ r (ℓ * d) ≤ hWeight c a k₁ r d / ((ℓ : ℝ) - 1) := by
  have hℓ1 : (1 : ℝ) < ℓ := by exact_mod_cast hℓ.one_lt
  have hpos : 0 < (ℓ : ℝ) - 1 := by linarith
  have hnk : Nat.Coprime ℓ k₁ :=
    (Nat.Prime.coprime_iff_not_dvd hℓ).2 (fun h => hnd (Dvd.dvd.mul_left h _))
  by_cases hc : (Nat.Coprime (ℓ * d) ((c : ℤ) * a).natAbs ∧
      Nat.gcd (ℓ * d) k₁ ∣ Int.gcd ((c : ℤ) * r - a) k₁)
  · have hg : Nat.gcd (ℓ * d) k₁ = Nat.gcd d k₁ := Nat.Coprime.gcd_mul_left_cancel d hnk
    have hc' : (Nat.Coprime d ((c : ℤ) * a).natAbs ∧
        Nat.gcd d k₁ ∣ Int.gcd ((c : ℤ) * r - a) k₁) :=
      ⟨(Nat.coprime_mul_iff_left.1 hc.1).2, by rw [← hg]; exact hc.2⟩
    have e1 : hWeight c a k₁ r (ℓ * d) = 1 / (Nat.totient (Nat.lcm (ℓ * d) k₁) : ℝ) := by
      unfold hWeight; rw [if_pos hc]
    have e2 : hWeight c a k₁ r d = 1 / (Nat.totient (Nat.lcm d k₁) : ℝ) := by
      unfold hWeight; rw [if_pos hc']
    rw [e1, e2, lcm_mul_cop ℓ d k₁ (by omega) hnk]
    have hLpos : 0 < Nat.lcm d k₁ := Nat.lcm_pos (by omega) (by omega)
    have hφL : (0 : ℝ) < (Nat.totient (Nat.lcm d k₁) : ℝ) := by
      exact_mod_cast Nat.totient_pos.2 hLpos
    have hφ : (Nat.totient (Nat.lcm d k₁) : ℝ) * ((ℓ : ℝ) - 1)
        ≤ (Nat.totient (ℓ * Nat.lcm d k₁) : ℝ) := by
      by_cases hdiv : ℓ ∣ Nat.lcm d k₁
      · rw [Nat.totient_mul_of_prime_of_dvd hℓ hdiv]
        push_cast
        nlinarith
      · rw [Nat.totient_mul_of_prime_of_not_dvd hℓ hdiv, Nat.cast_mul,
          Nat.cast_sub hℓ.one_le]
        push_cast
        nlinarith
    rw [div_div]
    exact one_div_le_one_div_of_le (mul_pos hφL hpos) hφ
  · have h0 : hWeight c a k₁ r (ℓ * d) = 0 := by unfold hWeight; rw [if_neg hc]
    rw [h0]
    exact div_nonneg (hW_nonneg c a k₁ r d) hpos.le

/-! ### part (d), abstractly -/

private lemma part_d_abs (h : ℕ → ℝ) (κ γ C : ℝ) (hh : ∀ d, |h d| ≤ 1)
    (hb : ∀ t : ℝ, 1 ≤ t → |(∑ d ∈ Finset.Icc 1 ⌊t⌋₊, h d) - (κ * Real.log t + γ)|
      ≤ C * t ^ (-(1 : ℝ) / 3)) :
    ∃ Cd : ℝ, ∀ t : ℝ, 0 < t →
      ∑ d ∈ (Finset.Icc 1 ⌊5 * t⌋₊).filter (fun d : ℕ => t < d), h d ≤ Cd := by
  have hC : 0 ≤ C := by
    have := le_trans (abs_nonneg _) (hb 1 le_rfl)
    simpa using this
  refine ⟨|κ| * Real.log 5 + 2 * C + 4, ?_⟩
  intro t ht
  have hl5 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have hκ : 0 ≤ |κ| * Real.log 5 := by positivity
  by_cases ht1 : 1 ≤ t
  · have h5 : (1 : ℝ) ≤ 5 * t := by linarith
    have hfl : ⌊t⌋₊ ≤ ⌊5 * t⌋₊ := Nat.floor_le_floor (by linarith)
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 ⌊5 * t⌋₊)
      (fun d : ℕ => t < d) h
    have hnot : (Finset.Icc 1 ⌊5 * t⌋₊).filter (fun d : ℕ => ¬ (t < d)) = Finset.Icc 1 ⌊t⌋₊ := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, not_lt]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩
        exact ⟨h1, Nat.le_floor h3⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, h2.trans hfl⟩, (Nat.le_floor_iff (by linarith)).1 h2⟩
    rw [hnot] at hsplit
    have e1 := hb (5 * t) h5
    have e2 := hb t ht1
    have p1 : (5 * t) ^ (-(1 : ℝ) / 3) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h5 (by norm_num)
    have p2 : t ^ (-(1 : ℝ) / 3) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos ht1 (by norm_num)
    have hlog : Real.log (5 * t) = Real.log 5 + Real.log t :=
      Real.log_mul (by norm_num) (by linarith)
    have hC1 : C * (5 * t) ^ (-(1 : ℝ) / 3) ≤ C := mul_le_of_le_one_right hC p1
    have hC2 : C * t ^ (-(1 : ℝ) / 3) ≤ C := mul_le_of_le_one_right hC p2
    rw [abs_le] at e1 e2
    have : (∑ d ∈ (Finset.Icc 1 ⌊5 * t⌋₊).filter (fun d : ℕ => t < d), h d)
        = (∑ d ∈ Finset.Icc 1 ⌊5 * t⌋₊, h d) - ∑ d ∈ Finset.Icc 1 ⌊t⌋₊, h d := by linarith
    rw [this]
    have : κ * Real.log 5 ≤ |κ| * Real.log 5 :=
      mul_le_mul_of_nonneg_right (le_abs_self κ) hl5
    rw [hlog] at e1
    nlinarith [e1.1, e1.2, e2.1, e2.2]
  · push_neg at ht1
    have hfl : ⌊5 * t⌋₊ < 5 := (Nat.floor_lt (by linarith)).2 (by push_cast; linarith)
    calc ∑ d ∈ (Finset.Icc 1 ⌊5 * t⌋₊).filter (fun d : ℕ => t < d), h d
        ≤ ∑ d ∈ (Finset.Icc 1 ⌊5 * t⌋₊).filter (fun d : ℕ => t < d), (1 : ℝ) :=
          Finset.sum_le_sum (fun d _ => (le_abs_self _).trans (hh d))
      _ = (((Finset.Icc 1 ⌊5 * t⌋₊).filter (fun d : ℕ => t < d)).card : ℝ) := by simp
      _ ≤ 4 := by
          have h1 : ((Finset.Icc 1 ⌊5 * t⌋₊).filter (fun d : ℕ => t < d)).card ≤ 4 := by
            calc _ ≤ (Finset.Icc 1 ⌊5 * t⌋₊).card := Finset.card_filter_le _ _
              _ = ⌊5 * t⌋₊ := by simp
              _ ≤ 4 := by omega
          exact_mod_cast h1
      _ ≤ |κ| * Real.log 5 + 2 * C + 4 := by linarith

/-! ### part (a) -/

private lemma part_a_pos (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (ha : a ≠ 0) (hca : IsCoprime (c : ℤ) a)
    (k₁ : ℕ) (hk₁ : 1 ≤ k₁) (r : ℤ) (hr : IsCoprime r (k₁ : ℤ)) (d : ℕ) (hd : 1 ≤ d)
    (hpos : 0 < hWeight c a k₁ r d) :
    ∃ t : ℤ, IsCoprime t (Nat.lcm d k₁ : ℤ) ∧
      ∀ p : ℕ, p.Prime → (|a| + c + k₁ : ℤ) < p →
        (((p : ℤ) ≡ r [ZMOD k₁] ∧ (d : ℤ) ∣ (c : ℤ) * p - a) ↔
          (p : ℤ) ≡ t [ZMOD (Nat.lcm d k₁)]) := by
  have hcond : Nat.Coprime d ((c : ℤ) * a).natAbs ∧
      Nat.gcd d k₁ ∣ Int.gcd ((c : ℤ) * r - a) k₁ := by
    by_contra hcon
    unfold hWeight at hpos
    rw [if_neg hcon] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨hdw, hgg⟩ := hcond
  have hnat : ((c : ℤ) * a).natAbs = c * a.natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  rw [hnat] at hdw
  have hdc : Nat.Coprime d c := (Nat.coprime_mul_iff_right.1 hdw).1
  have hda : Nat.Coprime d a.natAbs := (Nat.coprime_mul_iff_right.1 hdw).2
  have hcd : IsCoprime (c : ℤ) (d : ℤ) := Nat.isCoprime_iff_coprime.2 hdc.symm
  have had : IsCoprime a (d : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    show Nat.gcd a.natAbs (d : ℤ).natAbs = 1
    rw [Int.natAbs_natCast]
    exact hda.symm
  obtain ⟨u, v, huv⟩ := hcd
  set b : ℤ := a * u with hb
  have hcu : (d : ℤ) ∣ (c : ℤ) * u - 1 := ⟨-v, by linarith⟩
  have hcu' : (d : ℤ) ∣ u * (c : ℤ) - 1 := ⟨-v, by linarith⟩
  have hkey : ∀ p : ℤ, (d : ℤ) ∣ (c : ℤ) * p - a ↔ (d : ℤ) ∣ b - p := by
    intro p
    constructor
    · intro h1
      have h2 : (d : ℤ) ∣ u * ((c : ℤ) * p - a) := Dvd.dvd.mul_left h1 _
      have h3 : (d : ℤ) ∣ p * (u * (c : ℤ) - 1) := Dvd.dvd.mul_left hcu' _
      have : b - p = -(u * ((c : ℤ) * p - a)) + p * (u * (c : ℤ) - 1) := by rw [hb]; ring
      rw [this]; exact dvd_add (dvd_neg.2 h2) h3
    · intro h1
      have h2 : (d : ℤ) ∣ (c : ℤ) * (b - p) := Dvd.dvd.mul_left h1 _
      have h3 : (d : ℤ) ∣ a * ((c : ℤ) * u - 1) := Dvd.dvd.mul_left hcu _
      have : (c : ℤ) * p - a = -((c : ℤ) * (b - p)) + a * ((c : ℤ) * u - 1) := by rw [hb]; ring
      rw [this]; exact dvd_add (dvd_neg.2 h2) h3
  -- compatibility
  obtain ⟨g, hg⟩ : ∃ g : ℕ, g = Nat.gcd d k₁ := ⟨_, rfl⟩
  rw [← hg] at hgg
  have hgd : (g : ℤ) ∣ (d : ℤ) := by
    rw [hg]; exact Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left d k₁)
  have hgk : (g : ℤ) ∣ (k₁ : ℤ) := by
    rw [hg]; exact Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right d k₁)
  have hgcr : (g : ℤ) ∣ (c : ℤ) * r - a :=
    (Int.natCast_dvd_natCast.2 hgg).trans (Int.gcd_dvd_left _ _)
  have hgbr : (g : ℤ) ∣ b - r := by
    have h2 : (g : ℤ) ∣ u * ((c : ℤ) * r - a) := Dvd.dvd.mul_left hgcr _
    have h3 : (g : ℤ) ∣ r * (u * (c : ℤ) - 1) := Dvd.dvd.mul_left (hgd.trans hcu') _
    have : b - r = -(u * ((c : ℤ) * r - a)) + r * (u * (c : ℤ) - 1) := by rw [hb]; ring
    rw [this]; exact dvd_add (dvd_neg.2 h2) h3
  obtain ⟨q, hq⟩ := hgbr
  have hbez := Int.gcd_eq_gcd_ab (d : ℤ) (k₁ : ℤ)
  rw [Int.gcd_natCast_natCast] at hbez
  obtain ⟨x, hx⟩ : ∃ x, x = Int.gcdA (d : ℤ) (k₁ : ℤ) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = Int.gcdB (d : ℤ) (k₁ : ℤ) := ⟨_, rfl⟩
  rw [← hx, ← hy] at hbez
  have hbez' : (g : ℤ) = (d : ℤ) * x + (k₁ : ℤ) * y := by rw [hg]; exact hbez
  set t : ℤ := r + (k₁ : ℤ) * y * q with ht
  have htk : (k₁ : ℤ) ∣ t - r := ⟨y * q, by rw [ht]; ring⟩
  have htd : (d : ℤ) ∣ t - b := ⟨-(q * x), by
    have : t - b = q * ((k₁ : ℤ) * y - g) := by rw [ht]; linarith
    rw [this, hbez']; ring⟩
  refine ⟨t, ?_, ?_⟩
  · -- coprimality
    have hbd : IsCoprime b (d : ℤ) := by
      rw [hb]
      refine IsCoprime.mul_left had ?_
      exact ⟨c, v, by linarith⟩
    have htd' : IsCoprime t (d : ℤ) := by
      obtain ⟨s, hs⟩ := htd
      have : t = b + (d : ℤ) * s := by linarith
      rw [this]
      exact hbd.add_mul_left_left s
    have htk' : IsCoprime t (k₁ : ℤ) := by
      obtain ⟨s, hs⟩ := htk
      have : t = r + (k₁ : ℤ) * s := by linarith
      rw [this]
      exact hr.add_mul_left_left s
    have hdvd : ((Nat.lcm d k₁ : ℕ) : ℤ) ∣ (d : ℤ) * (k₁ : ℤ) := by
      rw [dvd_lcm_int]
      exact ⟨dvd_mul_right _ _, dvd_mul_left _ _⟩
    exact (IsCoprime.mul_right htd' htk').of_isCoprime_of_dvd_right hdvd
  · intro p hp hbig
    have hpt : ((p : ℤ) ≡ t [ZMOD ((Nat.lcm d k₁ : ℕ) : ℤ)]) ↔
        ((d : ℤ) ∣ t - p ∧ (k₁ : ℤ) ∣ t - p) := by
      rw [Int.modEq_iff_dvd, dvd_lcm_int]
    rw [hpt, Int.modEq_iff_dvd, hkey]
    constructor
    · rintro ⟨h1, h2⟩
      constructor
      · have : t - (p : ℤ) = (t - b) + (b - p) := by ring
        rw [this]; exact dvd_add htd h2
      · have : t - (p : ℤ) = (t - r) + (r - p) := by ring
        rw [this]; exact dvd_add htk h1
    · rintro ⟨h1, h2⟩
      constructor
      · have : r - (p : ℤ) = -(t - r) + (t - p) := by ring
        rw [this]; exact dvd_add (dvd_neg.2 htk) h2
      · have : b - (p : ℤ) = -(t - b) + (t - p) := by ring
        rw [this]; exact dvd_add (dvd_neg.2 htd) h1

private lemma part_a_zero (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (ha : a ≠ 0) (hca : IsCoprime (c : ℤ) a)
    (k₁ : ℕ) (hk₁ : 1 ≤ k₁) (r : ℤ) (d : ℕ) (hd : 1 ≤ d)
    (hz : hWeight c a k₁ r d = 0) :
    ∀ p : ℕ, p.Prime → (|a| + c + k₁ : ℤ) < p → (p : ℤ) ≡ r [ZMOD k₁] →
      ¬ (d : ℤ) ∣ (c : ℤ) * p - a := by
  intro p hp hbig hmod hdvd
  have hpa : |a| < (p : ℤ) := by
    have h1 : (0 : ℤ) ≤ c := by positivity
    have h2 : (0 : ℤ) ≤ k₁ := by positivity
    linarith
  have hncond : ¬ (Nat.Coprime d ((c : ℤ) * a).natAbs ∧
      Nat.gcd d k₁ ∣ Int.gcd ((c : ℤ) * r - a) k₁) := by
    intro hcon
    unfold hWeight at hz
    rw [if_pos hcon] at hz
    have : 0 < Nat.totient (Nat.lcm d k₁) := Nat.totient_pos.2 (Nat.lcm_pos (by omega) (by omega))
    have : (0 : ℝ) < Nat.totient (Nat.lcm d k₁) := by exact_mod_cast this
    have : (0 : ℝ) < 1 / (Nat.totient (Nat.lcm d k₁) : ℝ) := by positivity
    linarith
  by_cases hdw : Nat.Coprime d ((c : ℤ) * a).natAbs
  · apply hncond
    refine ⟨hdw, ?_⟩
    obtain ⟨g, hg⟩ : ∃ g : ℕ, g = Nat.gcd d k₁ := ⟨_, rfl⟩
    rw [← hg]
    have hgd : (g : ℤ) ∣ (d : ℤ) := by
      rw [hg]; exact Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left d k₁)
    have hgk : (g : ℤ) ∣ (k₁ : ℤ) := by
      rw [hg]; exact Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right d k₁)
    have h1 : (g : ℤ) ∣ (c : ℤ) * p - a := hgd.trans hdvd
    have h2 : (g : ℤ) ∣ r - p := hgk.trans ((Int.modEq_iff_dvd.1 hmod))
    have h3 : (g : ℤ) ∣ (c : ℤ) * r - a := by
      have : (c : ℤ) * r - a = ((c : ℤ) * p - a) + (c : ℤ) * (r - p) := by ring
      rw [this]; exact dvd_add h1 (Dvd.dvd.mul_left h2 _)
    exact Int.dvd_gcd h3 hgk
  · exfalso
    obtain ⟨q, hq, hqd, hqw⟩ := Nat.Prime.not_coprime_iff_dvd.1 hdw
    have h1 : (q : ℤ) ∣ (c : ℤ) * p - a := (Int.natCast_dvd_natCast.2 hqd).trans hdvd
    have h2 : (q : ℤ) ∣ (c : ℤ) * a := Int.natCast_dvd.2 hqw
    obtain ⟨hna, hnc⟩ := prime_aux c a ha hca p hp hpa q hq h1
    rcases (Nat.prime_iff_prime_int.mp hq).dvd_or_dvd h2 with h | h
    · exact hnc h
    · exact hna h

/-! ### smooth part and decomposition -/

private noncomputable def smPart (k d : ℕ) : ℕ := Nat.gcd d (k ^ d)

private lemma smPart_dvd (k d : ℕ) : smPart k d ∣ d := Nat.gcd_dvd_left _ _

private lemma smPart_pos (k d : ℕ) (hd : 0 < d) : 0 < smPart k d := Nat.gcd_pos_of_pos_left _ hd

private lemma smPart_pf (k d : ℕ) (hk : k ≠ 0) : (smPart k d).primeFactors ⊆ k.primeFactors := by
  intro p hp
  by_cases hd : d = 0
  · subst hd
    have : smPart k 0 = 1 := by simp [smPart]
    rw [this] at hp
    simp at hp
  · have h1 := Nat.primeFactors_mono (Nat.gcd_dvd_right d (k ^ d)) (pow_ne_zero _ hk) hp
    rwa [Nat.primeFactors_pow _ hd] at h1

private lemma rest_cop (k d : ℕ) (hk : k ≠ 0) (hd : d ≠ 0) : Nat.Coprime (d / smPart k d) k := by
  by_contra hcon
  obtain ⟨p, hp, h1, h2⟩ := Nat.Prime.not_coprime_iff_dvd.1 hcon
  have hkd : k ^ d ≠ 0 := pow_ne_zero _ hk
  have hdvd : smPart k d ∣ d := smPart_dvd k d
  have hq0 : d / smPart k d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hdvd)
      (smPart_pos k d (Nat.pos_of_ne_zero hd))).ne'
  have hfp := Nat.Prime.factorization_pos_of_dvd hp hq0 h1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply] at hfp
  have hvp : (smPart k d).factorization p = d.factorization p ⊓ (k ^ d).factorization p := by
    unfold smPart
    rw [Nat.factorization_gcd hd hkd, Finsupp.inf_apply]
  have hkp : (k ^ d).factorization p = d * k.factorization p := by
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  have hk1 : 1 ≤ k.factorization p := Nat.Prime.factorization_pos_of_dvd hp hk h2
  have hlt := Nat.factorization_lt p hd
  have hle : d.factorization p ≤ d * k.factorization p :=
    calc d.factorization p ≤ d := hlt.le
      _ = d * 1 := (mul_one d).symm
      _ ≤ d * k.factorization p := Nat.mul_le_mul_left _ hk1
  have hmin : (smPart k d).factorization p = d.factorization p := by
    rw [hvp, hkp]; exact inf_eq_left.2 hle
  rw [hmin, Nat.sub_self] at hfp
  exact lt_irrefl _ hfp

private lemma smPart_mul (k d₁ d₂ : ℕ) (hk : k ≠ 0) (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (hsm : d₁.primeFactors ⊆ k.primeFactors) (hcop : Nat.Coprime d₂ k) :
    smPart k (d₁ * d₂) = d₁ := by
  unfold smPart
  have h1 : Nat.Coprime d₂ (k ^ (d₁ * d₂)) := Nat.Coprime.pow_right _ hcop
  rw [Nat.Coprime.gcd_mul_right_cancel d₁ h1]
  apply Nat.gcd_eq_left
  rw [← Nat.factorization_prime_le_iff_dvd hd₁ (pow_ne_zero _ hk)]
  intro p hp
  by_cases hpk : p ∈ k.primeFactors
  · have hk1 : 1 ≤ k.factorization p :=
      Nat.Prime.factorization_pos_of_dvd hp hk (Nat.dvd_of_mem_primeFactors hpk)
    have hlt := Nat.factorization_lt p hd₁
    have hd2 : 1 ≤ d₂ := Nat.pos_of_ne_zero hd₂
    rw [Nat.factorization_pow]
    simp only [Finsupp.smul_apply, smul_eq_mul]
    have h3 : 1 ≤ d₂ * k.factorization p := by
      have := Nat.mul_le_mul hd2 hk1
      simpa using this
    calc d₁.factorization p ≤ d₁ := hlt.le
      _ = d₁ * 1 := (mul_one _).symm
      _ ≤ d₁ * (d₂ * k.factorization p) := Nat.mul_le_mul_left _ h3
      _ = d₁ * d₂ * k.factorization p := by ring
  · have hnd : ¬ p ∣ d₁ := fun h => hpk (hsm (Nat.mem_primeFactors.2 ⟨hp, h, hd₁⟩))
    rw [Nat.factorization_eq_zero_of_not_dvd hnd]
    exact Nat.zero_le _

private lemma cop_of_smooth (k d₁ d₂ : ℕ) (hd₁ : d₁ ≠ 0) (hsm : d₁.primeFactors ⊆ k.primeFactors)
    (hcop : Nat.Coprime d₂ k) : Nat.Coprime d₂ d₁ := by
  apply Nat.coprime_of_dvd
  intro p hp h2 h1
  have : p ∈ k.primeFactors := hsm (Nat.mem_primeFactors.2 ⟨hp, h1, hd₁⟩)
  exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt h2 (Nat.dvd_of_mem_primeFactors this)) hcop

/-- the multiplicativity relation of `hWeight` -/
private lemma hW_mul (c : ℕ) (a : ℤ) (k₁ : ℕ) (hk₁ : 1 ≤ k₁) (r : ℤ) (d₁ d₂ : ℕ) (hd₁ : 1 ≤ d₁)
    (hd₂ : 1 ≤ d₂) (hc₂ : Nat.Coprime d₂ k₁) (hc₁ : Nat.Coprime d₂ d₁) :
    hWeight c a k₁ r (d₁ * d₂) = hWeight c a k₁ r d₁ *
      (if Nat.Coprime d₂ ((c : ℤ) * a).natAbs then 1 / (Nat.totient d₂ : ℝ) else 0) := by
  have hg : Nat.gcd (d₁ * d₂) k₁ = Nat.gcd d₁ k₁ := Nat.Coprime.gcd_mul_right_cancel d₁ hc₂
  have hl : Nat.lcm (d₁ * d₂) k₁ = d₂ * Nat.lcm d₁ k₁ := by
    rw [mul_comm d₁ d₂]; exact lcm_mul_cop d₂ d₁ k₁ (by omega) hc₂
  have hLd : Nat.Coprime d₂ (Nat.lcm d₁ k₁) := by
    have h1 : Nat.Coprime d₂ (d₁ * k₁) := Nat.Coprime.mul_right hc₁ hc₂
    exact Nat.Coprime.coprime_dvd_right
      (Nat.lcm_dvd (dvd_mul_right d₁ k₁) (dvd_mul_left k₁ d₁)) h1
  by_cases h2 : Nat.Coprime d₂ ((c : ℤ) * a).natAbs
  · rw [if_pos h2]
    by_cases h1 : Nat.Coprime d₁ ((c : ℤ) * a).natAbs ∧
        Nat.gcd d₁ k₁ ∣ Int.gcd ((c : ℤ) * r - a) k₁
    · have h12 : Nat.Coprime (d₁ * d₂) ((c : ℤ) * a).natAbs ∧
          Nat.gcd (d₁ * d₂) k₁ ∣ Int.gcd ((c : ℤ) * r - a) k₁ :=
        ⟨Nat.coprime_mul_iff_left.2 ⟨h1.1, h2⟩, by rw [hg]; exact h1.2⟩
      have e1 : hWeight c a k₁ r (d₁ * d₂) = 1 / (Nat.totient (Nat.lcm (d₁ * d₂) k₁) : ℝ) := by
        unfold hWeight; rw [if_pos h12]
      have e2 : hWeight c a k₁ r d₁ = 1 / (Nat.totient (Nat.lcm d₁ k₁) : ℝ) := by
        unfold hWeight; rw [if_pos h1]
      rw [e1, e2, hl, Nat.totient_mul hLd, Nat.cast_mul, one_div_mul_one_div_rev]
    · have h12 : ¬ (Nat.Coprime (d₁ * d₂) ((c : ℤ) * a).natAbs ∧
          Nat.gcd (d₁ * d₂) k₁ ∣ Int.gcd ((c : ℤ) * r - a) k₁) := by
        rintro ⟨hh1, hh2⟩
        apply h1
        exact ⟨(Nat.coprime_mul_iff_left.1 hh1).1, by rw [← hg]; exact hh2⟩
      have e1 : hWeight c a k₁ r (d₁ * d₂) = 0 := by unfold hWeight; rw [if_neg h12]
      have e2 : hWeight c a k₁ r d₁ = 0 := by unfold hWeight; rw [if_neg h1]
      rw [e1, e2, zero_mul]
  · rw [if_neg h2, mul_zero]
    have h12 : ¬ (Nat.Coprime (d₁ * d₂) ((c : ℤ) * a).natAbs ∧
          Nat.gcd (d₁ * d₂) k₁ ∣ Int.gcd ((c : ℤ) * r - a) k₁) := by
      rintro ⟨hh1, _⟩
      exact h2 (Nat.coprime_mul_iff_left.1 hh1).2
    unfold hWeight; rw [if_neg h12]

private lemma hW_zero (c : ℕ) (a : ℤ) (k₁ : ℕ) (r : ℤ) : hWeight c a k₁ r 0 = 0 := by
  unfold hWeight
  split_ifs <;> simp

private lemma H_decomp (c : ℕ) (a : ℤ) (k₁ : ℕ) (hk₁ : 1 ≤ k₁) (r : ℤ) (n : ℕ) :
    ∑ d ∈ Finset.Icc 1 n, hWeight c a k₁ r d
    = ∑ d₁ ∈ (Finset.Icc 1 n).filter (fun d => d.primeFactors ⊆ k₁.primeFactors),
        hWeight c a k₁ r d₁ *
          ∑ d₂ ∈ (Finset.Icc 1 (n / d₁)).filter
            (fun d₂ => Nat.Coprime d₂ (((c : ℤ) * a).natAbs * k₁)), 1 / (Nat.totient d₂ : ℝ) := by
  have hk0 : k₁ ≠ 0 := by omega
  have hmaps : ∀ d ∈ Finset.Icc 1 n, smPart k₁ d ∈
      (Finset.Icc 1 n).filter (fun d => d.primeFactors ⊆ k₁.primeFactors) := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hd0 : 0 < d := by omega
    exact ⟨⟨smPart_pos k₁ d hd0, (Nat.le_of_dvd hd0 (smPart_dvd k₁ d)).trans hd.2⟩,
      smPart_pf k₁ d hk0⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl (fun d₁ hd₁ => ?_)
  rw [Finset.mem_filter, Finset.mem_Icc] at hd₁
  obtain ⟨⟨hd1, hdn⟩, hsm⟩ := hd₁
  have hd₁0 : d₁ ≠ 0 := by omega
  have hd₁pos : 0 < d₁ := by omega
  have hfib : ∑ x ∈ (Finset.Icc 1 n).filter (fun x => smPart k₁ x = d₁), hWeight c a k₁ r x
      = ∑ d₂ ∈ (Finset.Icc 1 (n / d₁)).filter (fun d₂ => Nat.Coprime d₂ k₁),
          hWeight c a k₁ r (d₁ * d₂) := by
    symm
    refine Finset.sum_nbij (fun d₂ => d₁ * d₂) ?_ ?_ ?_ ?_
    · intro d₂ hd₂
      rw [Finset.mem_filter, Finset.mem_Icc] at hd₂
      obtain ⟨⟨h1, h2⟩, h3⟩ := hd₂
      rw [Finset.mem_filter, Finset.mem_Icc]
      have hpos : 0 < d₁ * d₂ := Nat.mul_pos hd₁pos (by omega)
      refine ⟨⟨by omega, ?_⟩, smPart_mul k₁ d₁ d₂ hk0 hd₁0 (by omega) hsm h3⟩
      have := (Nat.le_div_iff_mul_le hd₁pos).1 h2
      rw [mul_comm]; exact this
    · intro x _ y _ hxy
      exact Nat.eq_of_mul_eq_mul_left hd₁pos hxy
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hx
      obtain ⟨⟨h1, h2⟩, h3⟩ := hx
      have hdvd : d₁ ∣ x := by rw [← h3]; exact smPart_dvd k₁ x
      obtain ⟨d₂, hd₂⟩ := hdvd
      refine ⟨d₂, ?_, hd₂.symm⟩
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      have hd₂0 : d₂ ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hd₂
        omega
      have hcop := rest_cop k₁ x hk0 (by omega)
      have hdiv : x / smPart k₁ x = d₂ := by
        rw [h3, hd₂]; exact Nat.mul_div_cancel_left d₂ hd₁pos
      rw [hdiv] at hcop
      refine ⟨⟨by omega, ?_⟩, hcop⟩
      rw [Nat.le_div_iff_mul_le hd₁pos, mul_comm]
      rw [hd₂] at h2
      exact h2
    · intro d₂ _
      rfl
  rw [hfib, Finset.mul_sum]
  have hsum : ∑ d₂ ∈ (Finset.Icc 1 (n / d₁)).filter (fun d₂ => Nat.Coprime d₂ k₁),
        hWeight c a k₁ r (d₁ * d₂)
      = ∑ d₂ ∈ (Finset.Icc 1 (n / d₁)).filter (fun d₂ => Nat.Coprime d₂ k₁),
          hWeight c a k₁ r d₁ *
            (if Nat.Coprime d₂ ((c : ℤ) * a).natAbs then 1 / (Nat.totient d₂ : ℝ) else 0) := by
    refine Finset.sum_congr rfl (fun d₂ hd₂ => ?_)
    rw [Finset.mem_filter, Finset.mem_Icc] at hd₂
    exact hW_mul c a k₁ hk₁ r d₁ d₂ hd1 hd₂.1.1 hd₂.2 (cop_of_smooth k₁ d₁ d₂ hd₁0 hsm hd₂.2)
  rw [hsum, ← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun d₂ _ => ?_)
  by_cases h1 : Nat.Coprime d₂ k₁
  · by_cases h2 : Nat.Coprime d₂ ((c : ℤ) * a).natAbs
    · have h12 : Nat.Coprime d₂ (((c : ℤ) * a).natAbs * k₁) :=
        Nat.coprime_mul_iff_right.2 ⟨h2, h1⟩
      rw [if_pos h1, if_pos h2, if_pos h12]
    · have h12 : ¬ Nat.Coprime d₂ (((c : ℤ) * a).natAbs * k₁) :=
        fun h => h2 (Nat.coprime_mul_iff_right.1 h).1
      rw [if_pos h1, if_neg h2, if_neg h12]
  · have h12 : ¬ Nat.Coprime d₂ (((c : ℤ) * a).natAbs * k₁) :=
      fun h => h1 (Nat.coprime_mul_iff_right.1 h).2
    rw [if_neg h1, if_neg h12]

/-! ### bounds -/

private lemma hW_bound (c : ℕ) (a : ℤ) (k₁ : ℕ) (hk₁ : 1 ≤ k₁) (r : ℤ) (d : ℕ) (hd : 1 ≤ d)
    (hsm : d.primeFactors ⊆ k₁.primeFactors) :
    hWeight c a k₁ r d ≤
      ((∏ p ∈ k₁.primeFactors, p : ℕ) : ℝ) / ((∏ p ∈ k₁.primeFactors, (p - 1) : ℕ) : ℝ) / d := by
  by_cases hcond : (Nat.Coprime d ((c : ℤ) * a).natAbs ∧
      Nat.gcd d k₁ ∣ Int.gcd ((c : ℤ) * r - a) k₁)
  · have e : hWeight c a k₁ r d = 1 / (Nat.totient (Nat.lcm d k₁) : ℝ) := by
      unfold hWeight; rw [if_pos hcond]
    rw [e]
    have hLpos : 0 < (Nat.lcm d k₁) := Nat.lcm_pos (by omega) (by omega)
    have hpf : (Nat.lcm d k₁).primeFactors = k₁.primeFactors := by
      apply Finset.Subset.antisymm
      · calc (Nat.lcm d k₁).primeFactors ⊆ (d * k₁).primeFactors :=
              Nat.primeFactors_mono (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
                (Nat.mul_pos (by omega) (by omega)).ne'
          _ = d.primeFactors ∪ k₁.primeFactors := Nat.primeFactors_mul (by omega) (by omega)
          _ ⊆ k₁.primeFactors := Finset.union_subset hsm (Finset.Subset.refl _)
      · exact Nat.primeFactors_mono (Nat.dvd_lcm_right d k₁) hLpos.ne'
    have h1 := Nat.totient_mul_prod_primeFactors (Nat.lcm d k₁)
    rw [hpf] at h1
    have h1R := congrArg (Nat.cast : ℕ → ℝ) h1
    rw [Nat.cast_mul, Nat.cast_mul] at h1R
    have hP : (0 : ℝ) < ((∏ p ∈ k₁.primeFactors, p : ℕ) : ℝ) := by
      have : 0 < (∏ p ∈ k₁.primeFactors, p : ℕ) :=
        Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
      exact_mod_cast this
    have hQ : (0 : ℝ) < ((∏ p ∈ k₁.primeFactors, (p - 1) : ℕ) : ℝ) := by
      have : 0 < (∏ p ∈ k₁.primeFactors, (p - 1) : ℕ) :=
        Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.2 (fun p hp => by
          have := (Nat.prime_of_mem_primeFactors hp).two_le; omega))
      exact_mod_cast this
    have hφ : (0 : ℝ) < (Nat.totient (Nat.lcm d k₁) : ℝ) := by exact_mod_cast Nat.totient_pos.2 hLpos
    have hdL : (d : ℝ) ≤ (Nat.lcm d k₁) := by exact_mod_cast Nat.le_of_dvd hLpos (Nat.dvd_lcm_left d k₁)
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    rw [div_div, div_le_div_iff₀ hφ (mul_pos hQ hd0)]
    nlinarith [mul_le_mul_of_nonneg_left hdL hQ.le]
  · have : hWeight c a k₁ r d = 0 := by unfold hWeight; rw [if_neg hcond]
    rw [this]
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    have hP : (0 : ℝ) ≤ ((∏ p ∈ k₁.primeFactors, p : ℕ) : ℝ) := by positivity
    positivity

private noncomputable def Bk (k₁ : ℕ) : ℝ :=
  ((∏ p ∈ k₁.primeFactors, p : ℕ) : ℝ) / ((∏ p ∈ k₁.primeFactors, (p - 1) : ℕ) : ℝ)

private lemma Bk_nonneg (k₁ : ℕ) : 0 ≤ Bk k₁ := by unfold Bk; positivity

private lemma hW_bound2 (c : ℕ) (a : ℤ) (k₁ : ℕ) (hk₁ : 1 ≤ k₁) (r : ℤ) (d : ℕ) (hd : 1 ≤ d)
    (hsm : d.primeFactors ⊆ k₁.primeFactors) :
    hWeight c a k₁ r d ≤ Bk k₁ * (d : ℝ)⁻¹ := by
  refine (hW_bound c a k₁ hk₁ r d hd hsm).trans ?_
  unfold Bk
  rw [div_eq_mul_inv]

private lemma W_summable (s : Finset ℕ) :
    Summable (fun d : ℕ => if d ∈ Nat.factoredNumbers s then (d : ℝ) ^ (-(1 : ℝ) / 2) else 0) := by
  let f : ℕ →* ℝ :=
    { toFun := fun n => ((n : ℝ)) ^ (-(1 : ℝ) / 2)
      map_one' := by simp
      map_mul' := fun m n => by
        push_cast
        exact Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _) }
  have hf : ∀ n : ℕ, f n = (n : ℝ) ^ (-(1 : ℝ) / 2) := fun n => rfl
  have hp : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
    intro p hp
    rw [hf, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by norm_num)
  have h1 := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric hp s).1
  have h2 : Summable ((Nat.factoredNumbers s).indicator (fun d : ℕ => ‖f d‖)) :=
    (summable_subtype_iff_indicator (f := fun d : ℕ => ‖f d‖) (s := Nat.factoredNumbers s)).1 h1
  refine h2.congr (fun d => ?_)
  by_cases hd : d ∈ Nat.factoredNumbers s
  · rw [Set.indicator_of_mem hd, if_pos hd, hf, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  · rw [Set.indicator_of_notMem hd, if_neg hd]

private lemma tail_pow (t d : ℝ) (ht : 1 ≤ t) (htd : t < d) :
    d⁻¹ ≤ t ^ (-(1 : ℝ) / 3) * d ^ (-(1 : ℝ) / 2) := by
  have hd0 : 0 < d := by linarith
  have hd1 : 1 ≤ d := by linarith
  have e1 : d⁻¹ = d ^ (-(1 : ℝ) / 2) * d ^ (-(1 : ℝ) / 2) := by
    have : (-(1 : ℝ) / 2 + -(1 : ℝ) / 2) = -1 := by norm_num
    rw [← Real.rpow_add hd0, this, Real.rpow_neg_one]
  have e2 : d ^ (-(1 : ℝ) / 2) ≤ t ^ (-(1 : ℝ) / 3) :=
    calc d ^ (-(1 : ℝ) / 2) ≤ d ^ (-(1 : ℝ) / 3) :=
          Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
      _ ≤ t ^ (-(1 : ℝ) / 3) := Real.rpow_le_rpow_of_nonpos (by linarith) htd.le (by norm_num)
  have hx : 0 ≤ d ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hd0.le _
  rw [e1]
  nlinarith

private lemma tail_log (d : ℝ) (hd : 1 ≤ d) :
    d⁻¹ * Real.log d ≤ 6 * (d ^ (-(1 : ℝ) / 2) * d ^ (-(1 : ℝ) / 3)) := by
  have hd0 : 0 < d := by linarith
  have h1 : Real.log d ≤ d ^ ((1 : ℝ) / 6) / (1 / 6) :=
    Real.log_le_rpow_div hd0.le (by norm_num)
  have e1 : d⁻¹ * d ^ ((1 : ℝ) / 6) = d ^ (-(1 : ℝ) / 2) * d ^ (-(1 : ℝ) / 3) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hd0, ← Real.rpow_add hd0]
    congr 1; norm_num
  have hinv : 0 ≤ d⁻¹ := by positivity
  calc d⁻¹ * Real.log d ≤ d⁻¹ * (d ^ ((1 : ℝ) / 6) / (1 / 6)) :=
        mul_le_mul_of_nonneg_left h1 hinv
    _ = 6 * (d⁻¹ * d ^ ((1 : ℝ) / 6)) := by field_simp
    _ = 6 * (d ^ (-(1 : ℝ) / 2) * d ^ (-(1 : ℝ) / 3)) := by rw [e1]

private lemma rpow_third_le_one (d : ℝ) (hd : 1 ≤ d) : d ^ (-(1 : ℝ) / 3) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos hd (by norm_num)

private lemma sum_icc_eq_range (f : ℕ → ℝ) (hf0 : f 0 = 0) (n : ℕ) :
    ∑ d ∈ Finset.Icc 1 n, f d = ∑ d ∈ Finset.range (n + 1), f d := by
  rw [Finset.sum_range_succ', hf0, add_zero]
  have : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [this, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel]
  exact Finset.sum_congr rfl (fun i _ => by rw [add_comm])

private lemma ring_floor_div (t : ℝ) (ht : 0 ≤ t) (d : ℕ) : ⌊t / (d : ℝ)⌋₊ = ⌊t⌋₊ / d :=
  Nat.floor_div_natCast t d


private lemma final_alg (κ' γ' S0 S1 S0n S1n τ0 τ1 T1 H L X Wn B C₃ : ℝ)
    (hH : H = (κ' * L + γ') * S0n - κ' * S1n + T1)
    (h0 : S0n + τ0 = S0) (h1 : S1n + τ1 = S1)
    (hL : 0 ≤ L) (hτ0 : 0 ≤ τ0) (hτ1 : 0 ≤ τ1) (hτ0le : τ0 ≤ B * X * Wn)
    (hτ1le : τ1 ≤ 6 * B * X * Wn) (hlog : L * τ0 ≤ τ1)
    (hT1 : |T1| ≤ |C₃| * B * Wn * X) :
    |H - ((κ' * S0) * L + (γ' * S0 - κ' * S1))|
      ≤ ((12 * |κ'| + |γ'|) * B * Wn + |C₃| * B * Wn) * X := by
  have e : H - ((κ' * S0) * L + (γ' * S0 - κ' * S1))
      = -(κ' * (L * τ0)) - γ' * τ0 + κ' * τ1 + T1 := by
    rw [hH]
    linear_combination (κ' * L + γ') * h0 - κ' * h1
  rw [e]
  have b1 : |κ' * (L * τ0)| ≤ |κ'| * (6 * B * X * Wn) := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hL hτ0)]
    calc |κ'| * (L * τ0) ≤ |κ'| * τ1 := mul_le_mul_of_nonneg_left hlog (abs_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hτ1le (abs_nonneg _)
  have b2 : |γ' * τ0| ≤ |γ'| * (B * X * Wn) := by
    rw [abs_mul, abs_of_nonneg hτ0]
    exact mul_le_mul_of_nonneg_left hτ0le (abs_nonneg _)
  have b3 : |κ' * τ1| ≤ |κ'| * (6 * B * X * Wn) := by
    rw [abs_mul, abs_of_nonneg hτ1]
    exact mul_le_mul_of_nonneg_left hτ1le (abs_nonneg _)
  have c1 := abs_le.1 b1
  have c2 := abs_le.1 b2
  have c3 := abs_le.1 b3
  have c4 := abs_le.1 hT1
  rw [abs_le]
  constructor <;> nlinarith [c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, c4.1, c4.2]

private lemma part_b (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (ha : a ≠ 0) (k₁ : ℕ) (hk₁ : 1 ≤ k₁) (r : ℤ) :
    ∃ κ γ C : ℝ, 0 < κ ∧ ∀ t : ℝ, 1 ≤ t →
      |(∑ d ∈ Finset.Icc 1 ⌊t⌋₊, hWeight c a k₁ r d) - (κ * Real.log t + γ)|
        ≤ C * t ^ (-(1 : ℝ) / 3) := by
  have hw1 : 1 ≤ ((c : ℤ) * a).natAbs := by
    have : ((c : ℤ) * a) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) ha
    exact Int.natAbs_pos.2 this
  obtain ⟨κ', γ', C₃, hκ', hphi⟩ := phi_reciprocal_mean (((c : ℤ) * a).natAbs * k₁)
    (Nat.mul_pos hw1 hk₁)
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = Bk k₁ := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hBdef]; exact Bk_nonneg k₁
  have hbound : ∀ d : ℕ, 1 ≤ d → d.primeFactors ⊆ k₁.primeFactors →
      hWeight c a k₁ r d ≤ B * (d : ℝ)⁻¹ := by
    intro d hd hsm; rw [hBdef]; exact hW_bound2 c a k₁ hk₁ r d hd hsm
  obtain ⟨h₁, hh₁⟩ : ∃ f : ℕ → ℝ, f = fun d =>
      if d.primeFactors ⊆ k₁.primeFactors then hWeight c a k₁ r d else 0 := ⟨_, rfl⟩
  obtain ⟨Wf, hWf⟩ : ∃ f : ℕ → ℝ, f = fun d =>
      if d ∈ Nat.factoredNumbers k₁.primeFactors then (d : ℝ) ^ (-(1 : ℝ) / 2) else 0 :=
    ⟨_, rfl⟩
  have hWf0 : ∀ d, 0 ≤ Wf d := by
    intro d; rw [hWf]; dsimp only; split_ifs
    · exact Real.rpow_nonneg (Nat.cast_nonneg _) _
    · exact le_rfl
  have hWsum : Summable Wf := by rw [hWf]; exact W_summable k₁.primeFactors
  obtain ⟨Winf, hWinf⟩ : ∃ x : ℝ, x = ∑' d, Wf d := ⟨_, rfl⟩
  have hWinf0 : 0 ≤ Winf := by rw [hWinf]; exact tsum_nonneg hWf0
  have hh₁0 : ∀ d, 0 ≤ h₁ d := by
    intro d; rw [hh₁]; dsimp only; split_ifs
    · exact hW_nonneg _ _ _ _ _
    · exact le_rfl
  have hh₁zero : h₁ 0 = 0 := by rw [hh₁]; simp [hW_zero]
  have hmemW : ∀ d : ℕ, 1 ≤ d →
      (d ∈ Nat.factoredNumbers k₁.primeFactors ↔ d.primeFactors ⊆ k₁.primeFactors) := by
    intro d hd
    rw [Nat.mem_factoredNumbers_iff_primeFactors_subset]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  have hh₁s : ∀ d : ℕ, d.primeFactors ⊆ k₁.primeFactors → h₁ d = hWeight c a k₁ r d := by
    intro d hsm; rw [hh₁]; dsimp only; rw [if_pos hsm]
  have hh₁n : ∀ d : ℕ, ¬ d.primeFactors ⊆ k₁.primeFactors → h₁ d = 0 := by
    intro d hsm; rw [hh₁]; dsimp only; rw [if_neg hsm]
  have hWfs : ∀ d : ℕ, 1 ≤ d → d.primeFactors ⊆ k₁.primeFactors →
      Wf d = (d : ℝ) ^ (-(1 : ℝ) / 2) := by
    intro d hd hsm; rw [hWf]; dsimp only; rw [if_pos ((hmemW d hd).2 hsm)]
  have hWfn : ∀ d : ℕ, 1 ≤ d → ¬ d.primeFactors ⊆ k₁.primeFactors → Wf d = 0 := by
    intro d hd hsm; rw [hWf]; dsimp only
    rw [if_neg (fun h => hsm ((hmemW d hd).1 h))]
  have hWf0' : Wf 0 = 0 := by
    rw [hWf]; dsimp only; rw [if_neg]; simp [Nat.factoredNumbers]
  -- domination
  have hdom0 : ∀ d, h₁ d ≤ B * Wf d := by
    intro d
    by_cases hd : d = 0
    · subst hd; rw [hh₁zero, hWf0']; simp
    · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd
      by_cases hsm : d.primeFactors ⊆ k₁.primeFactors
      · rw [hWfs d hd1 hsm, hh₁s d hsm]
        have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
        have : (d : ℝ)⁻¹ ≤ (d : ℝ) ^ (-(1 : ℝ) / 2) := by
          rw [← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_le hd1' (by norm_num)
        exact (hbound d hd1 hsm).trans (mul_le_mul_of_nonneg_left this hB0)
      · rw [hh₁n d hsm, hWfn d hd1 hsm]; simp
  have hdom1 : ∀ d, h₁ d * Real.log d ≤ 6 * B * Wf d := by
    intro d
    by_cases hd : d = 0
    · subst hd; rw [hh₁zero, hWf0']; simp
    · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd
      by_cases hsm : d.primeFactors ⊆ k₁.primeFactors
      · rw [hWfs d hd1 hsm, hh₁s d hsm]
        have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
        have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
        have hlog : 0 ≤ Real.log d := Real.log_nonneg hd1'
        have hl := tail_log d hd1'
        have hthird := rpow_third_le_one d hd1'
        have hx : 0 ≤ (d : ℝ) ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hd0.le _
        calc hWeight c a k₁ r d * Real.log d ≤ B * (d : ℝ)⁻¹ * Real.log d :=
              mul_le_mul_of_nonneg_right (hbound d hd1 hsm) hlog
          _ = B * ((d : ℝ)⁻¹ * Real.log d) := by ring
          _ ≤ B * (6 * ((d : ℝ) ^ (-(1 : ℝ) / 2) * (d : ℝ) ^ (-(1 : ℝ) / 3))) :=
              mul_le_mul_of_nonneg_left hl hB0
          _ ≤ B * (6 * ((d : ℝ) ^ (-(1 : ℝ) / 2) * 1)) := by
              apply mul_le_mul_of_nonneg_left _ hB0
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              exact mul_le_mul_of_nonneg_left hthird hx
          _ = 6 * B * (d : ℝ) ^ (-(1 : ℝ) / 2) := by ring
      · rw [hh₁n d hsm, hWfn d hd1 hsm]; simp
  have hh₁log0 : ∀ d, 0 ≤ h₁ d * Real.log d := by
    intro d
    by_cases hd : d = 0
    · subst hd; rw [hh₁zero]; simp
    · have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_ne_zero hd
      exact mul_nonneg (hh₁0 d) (Real.log_nonneg hd1')
  have hsum0 : Summable h₁ :=
    Summable.of_nonneg_of_le hh₁0 hdom0 (hWsum.mul_left B)
  have hsum1 : Summable (fun d => h₁ d * Real.log d) :=
    Summable.of_nonneg_of_le hh₁log0 hdom1 (hWsum.mul_left (6 * B))
  obtain ⟨S0, hS0⟩ : ∃ x : ℝ, x = ∑' d, h₁ d := ⟨_, rfl⟩
  obtain ⟨S1, hS1⟩ : ∃ x : ℝ, x = ∑' d, h₁ d * Real.log d := ⟨_, rfl⟩
  have hS0pos : 0 < S0 := by
    have h1 : h₁ 1 = 1 / (Nat.totient k₁ : ℝ) := by
      rw [hh₁s 1 (by simp)]
      have hc1 : Nat.Coprime 1 ((c : ℤ) * a).natAbs ∧
          Nat.gcd 1 k₁ ∣ Int.gcd ((c : ℤ) * r - a) k₁ :=
        ⟨Nat.coprime_one_left _, by simp⟩
      unfold hWeight
      rw [if_pos hc1, Nat.lcm_one_left]
    have hφ : (0 : ℝ) < (Nat.totient k₁ : ℝ) := by
      exact_mod_cast Nat.totient_pos.2 (by omega)
    have h3 := hsum0.le_tsum 1 (fun j _ => hh₁0 j)
    have h2 : 0 < h₁ 1 := by rw [h1]; positivity
    rw [hS0]; linarith
  refine ⟨κ' * S0, γ' * S0 - κ' * S1,
    ((12 * |κ'| + |γ'|) * B * Winf + |C₃| * B * Winf), mul_pos hκ' hS0pos, ?_⟩
  intro t ht
  have ht0 : 0 < t := by linarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌊t⌋₊ := ⟨_, rfl⟩
  rw [← hn]
  have hn1 : 1 ≤ n := by rw [hn]; exact Nat.le_floor (by simpa using ht)
  have hnt : (n : ℝ) ≤ t := by rw [hn]; exact Nat.floor_le ht0.le
  have htn : t < (n : ℝ) + 1 := by rw [hn]; exact Nat.lt_floor_add_one t
  have hX0 : 0 ≤ t ^ (-(1 : ℝ) / 3) := Real.rpow_nonneg ht0.le _
  have hlogt : 0 ≤ Real.log t := Real.log_nonneg ht
  obtain ⟨Ef, hEf⟩ : ∃ f : ℕ → ℝ, f = fun d =>
      (∑ d₂ ∈ (Finset.Icc 1 (n / d)).filter
        (fun d₂ => Nat.Coprime d₂ (((c : ℤ) * a).natAbs * k₁)), 1 / (Nat.totient d₂ : ℝ))
        - (κ' * Real.log (t / d) + γ') := ⟨_, rfl⟩
  have hdec := H_decomp c a k₁ hk₁ r n
  have hH : (∑ d ∈ Finset.Icc 1 n, hWeight c a k₁ r d)
      = (κ' * Real.log t + γ') * (∑ d ∈ Finset.Icc 1 n, h₁ d)
        - κ' * (∑ d ∈ Finset.Icc 1 n, h₁ d * Real.log d)
        + ∑ d ∈ Finset.Icc 1 n, h₁ d * Ef d := by
    rw [hdec, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    by_cases hsm : d.primeFactors ⊆ k₁.primeFactors
    · rw [if_pos hsm, hh₁s d hsm]
      have hd1 : (d : ℝ) ≠ 0 := by
        have := (Finset.mem_Icc.1 hd).1
        exact Nat.cast_ne_zero.2 (by omega)
      rw [hEf]
      dsimp only
      rw [Real.log_div ht0.ne' hd1]
      ring
    · rw [if_neg hsm, hh₁n d hsm]; ring
  -- tails
  have hS0split : (∑ d ∈ Finset.Icc 1 n, h₁ d) + ∑' i, h₁ (i + (n + 1)) = S0 := by
    rw [sum_icc_eq_range h₁ hh₁zero n, hS0]
    exact hsum0.sum_add_tsum_nat_add (n + 1)
  have hS1split : (∑ d ∈ Finset.Icc 1 n, h₁ d * Real.log d)
      + ∑' i : ℕ, h₁ (i + (n + 1)) * Real.log ((i + (n + 1) : ℕ) : ℝ) = S1 := by
    rw [sum_icc_eq_range (fun d => h₁ d * Real.log d) (by simp [hh₁zero]) n, hS1]
    exact hsum1.sum_add_tsum_nat_add (n + 1)
  have hWsplit : (∑ d ∈ Finset.range (n + 1), Wf d) + ∑' i, Wf (i + (n + 1)) = Winf := by
    rw [hWinf]; exact hWsum.sum_add_tsum_nat_add (n + 1)
  have hdt : ∀ i : ℕ, t < ((i + (n + 1) : ℕ) : ℝ) := by
    intro i
    push_cast
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    linarith
  have hterm0 : ∀ d : ℕ, t < (d : ℝ) → h₁ d ≤ B * t ^ (-(1 : ℝ) / 3) * Wf d := by
    intro d hd
    have hd1 : 1 ≤ d := by
      have h1d : (1 : ℝ) < d := by linarith
      have h' : 1 < d := by exact_mod_cast h1d
      omega
    by_cases hsm : d.primeFactors ⊆ k₁.primeFactors
    · rw [hWfs d hd1 hsm, hh₁s d hsm]
      have := tail_pow t d ht hd
      calc hWeight c a k₁ r d ≤ B * (d : ℝ)⁻¹ := hbound d hd1 hsm
        _ ≤ B * (t ^ (-(1 : ℝ) / 3) * (d : ℝ) ^ (-(1 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left this hB0
        _ = B * t ^ (-(1 : ℝ) / 3) * (d : ℝ) ^ (-(1 : ℝ) / 2) := by ring
    · rw [hh₁n d hsm, hWfn d hd1 hsm]; simp
  have hterm1 : ∀ d : ℕ, t < (d : ℝ) → h₁ d * Real.log d ≤ 6 * B * t ^ (-(1 : ℝ) / 3) * Wf d := by
    intro d hd
    have hd1 : 1 ≤ d := by
      have h1d : (1 : ℝ) < d := by linarith
      have h' : 1 < d := by exact_mod_cast h1d
      omega
    have hd0 : (0 : ℝ) < d := by linarith
    have hd1' : (1 : ℝ) ≤ d := by linarith
    by_cases hsm : d.primeFactors ⊆ k₁.primeFactors
    · rw [hWfs d hd1 hsm, hh₁s d hsm]
      have hlog : 0 ≤ Real.log d := Real.log_nonneg hd1'
      have hl := tail_log d hd1'
      have hx : 0 ≤ (d : ℝ) ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hd0.le _
      have h3 : (d : ℝ) ^ (-(1 : ℝ) / 3) ≤ t ^ (-(1 : ℝ) / 3) :=
        Real.rpow_le_rpow_of_nonpos ht0 hd.le (by norm_num)
      calc hWeight c a k₁ r d * Real.log d ≤ B * (d : ℝ)⁻¹ * Real.log d :=
            mul_le_mul_of_nonneg_right (hbound d hd1 hsm) hlog
        _ = B * ((d : ℝ)⁻¹ * Real.log d) := by ring
        _ ≤ B * (6 * ((d : ℝ) ^ (-(1 : ℝ) / 2) * (d : ℝ) ^ (-(1 : ℝ) / 3))) :=
            mul_le_mul_of_nonneg_left hl hB0
        _ ≤ B * (6 * ((d : ℝ) ^ (-(1 : ℝ) / 2) * t ^ (-(1 : ℝ) / 3))) := by
            apply mul_le_mul_of_nonneg_left _ hB0
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact mul_le_mul_of_nonneg_left h3 hx
        _ = 6 * B * t ^ (-(1 : ℝ) / 3) * (d : ℝ) ^ (-(1 : ℝ) / 2) := by ring
    · rw [hh₁n d hsm, hWfn d hd1 hsm]; simp
  have hshift : ∀ f : ℕ → ℝ, Summable f → Summable (fun i => f (i + (n + 1))) :=
    fun f hf => (summable_nat_add_iff (n + 1)).2 hf
  have hWtail : ∑' i, Wf (i + (n + 1)) ≤ Winf := by
    have : 0 ≤ ∑ d ∈ Finset.range (n + 1), Wf d := Finset.sum_nonneg (fun d _ => hWf0 d)
    linarith
  have hτ0nn : 0 ≤ ∑' i, h₁ (i + (n + 1)) := tsum_nonneg (fun i => hh₁0 _)
  have hτ0le : ∑' i, h₁ (i + (n + 1)) ≤ B * t ^ (-(1 : ℝ) / 3) * Winf := by
    have h1 : ∑' i, h₁ (i + (n + 1)) ≤ ∑' i, B * t ^ (-(1 : ℝ) / 3) * Wf (i + (n + 1)) :=
      (hshift _ hsum0).tsum_le_tsum (fun i => hterm0 _ (hdt i))
        ((hshift _ hWsum).mul_left _)
    rw [(hshift _ hWsum).tsum_mul_left] at h1
    have h3 : 0 ≤ B * t ^ (-(1 : ℝ) / 3) := mul_nonneg hB0 hX0
    exact h1.trans (mul_le_mul_of_nonneg_left hWtail h3)
  have hτ1nn : 0 ≤ ∑' i : ℕ, h₁ (i + (n + 1)) * Real.log ((i + (n + 1) : ℕ) : ℝ) :=
    tsum_nonneg (fun i => hh₁log0 _)
  have hτ1le : ∑' i : ℕ, h₁ (i + (n + 1)) * Real.log ((i + (n + 1) : ℕ) : ℝ)
      ≤ 6 * B * t ^ (-(1 : ℝ) / 3) * Winf := by
    have h1 : ∑' i : ℕ, h₁ (i + (n + 1)) * Real.log ((i + (n + 1) : ℕ) : ℝ)
        ≤ ∑' i, 6 * B * t ^ (-(1 : ℝ) / 3) * Wf (i + (n + 1)) :=
      (hshift (fun d => h₁ d * Real.log d) hsum1).tsum_le_tsum
        (fun i => hterm1 _ (hdt i)) ((hshift _ hWsum).mul_left _)
    rw [(hshift _ hWsum).tsum_mul_left] at h1
    have h3 : 0 ≤ 6 * B * t ^ (-(1 : ℝ) / 3) := mul_nonneg (mul_nonneg (by norm_num) hB0) hX0
    exact h1.trans (mul_le_mul_of_nonneg_left hWtail h3)
  have hlogτ : Real.log t * ∑' i, h₁ (i + (n + 1))
      ≤ ∑' i : ℕ, h₁ (i + (n + 1)) * Real.log ((i + (n + 1) : ℕ) : ℝ) := by
    rw [← (hshift _ hsum0).tsum_mul_left]
    refine Summable.tsum_le_tsum (fun i => ?_) ((hshift _ hsum0).mul_left _)
      (hshift (fun d => h₁ d * Real.log d) hsum1)
    have := Real.log_le_log ht0 (hdt i).le
    try dsimp only
    nlinarith [hh₁0 (i + (n + 1))]
  -- the error term T1
  have hT1 : |∑ d ∈ Finset.Icc 1 n, h₁ d * Ef d| ≤ |C₃| * B * Winf * t ^ (-(1 : ℝ) / 3) := by
    have hterm : ∀ d ∈ Finset.Icc 1 n,
        |h₁ d * Ef d| ≤ |C₃| * B * Wf d * t ^ (-(1 : ℝ) / 2) := by
      intro d hd
      rw [Finset.mem_Icc] at hd
      have hd0 : (0 : ℝ) < d := by exact_mod_cast hd.1
      have hdn : (d : ℝ) ≤ t := (by exact_mod_cast hd.2 : (d : ℝ) ≤ n).trans hnt
      have h1td : 1 ≤ t / d := by rw [le_div_iff₀ hd0]; linarith
      have hE := hphi (t / d) h1td
      rw [ring_floor_div t ht0.le d, ← hn] at hE
      have hE' : |Ef d| ≤ |C₃| * (t / d) ^ (-(1 : ℝ) / 2) := by
        have h2 : |Ef d| ≤ C₃ * (t / d) ^ (-(1 : ℝ) / 2) := by rw [hEf]; exact hE
        exact h2.trans (mul_le_mul_of_nonneg_right (le_abs_self C₃)
          (Real.rpow_nonneg (by positivity) _))
      rw [abs_mul, abs_of_nonneg (hh₁0 d)]
      by_cases hsm : d.primeFactors ⊆ k₁.primeFactors
      · have hd1 : 1 ≤ d := hd.1
        have hbd : h₁ d ≤ B * (d : ℝ)⁻¹ := by rw [hh₁s d hsm]; exact hbound d hd1 hsm
        have hpow : (t / d) ^ (-(1 : ℝ) / 2) * (d : ℝ)⁻¹
            = t ^ (-(1 : ℝ) / 2) * (d : ℝ) ^ (-(1 : ℝ) / 2) := by
          rw [Real.div_rpow ht0.le hd0.le, ← Real.rpow_neg_one]
          have hx : (d : ℝ) ^ (-(1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hd0 _).ne'
          have e : (d : ℝ) ^ (-(1 : ℝ)) = (d : ℝ) ^ (-(1 : ℝ) / 2) * (d : ℝ) ^ (-(1 : ℝ) / 2) := by
            rw [← Real.rpow_add hd0]; congr 1; norm_num
          rw [e, div_mul_eq_mul_div, div_eq_iff hx]
          ring
        have hpos : 0 ≤ (t / d) ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
        calc h₁ d * |Ef d| ≤ (B * (d : ℝ)⁻¹) * (|C₃| * (t / d) ^ (-(1 : ℝ) / 2)) :=
              mul_le_mul hbd hE' (abs_nonneg _) (mul_nonneg hB0 (inv_nonneg.2 hd0.le))
          _ = |C₃| * B * ((t / d) ^ (-(1 : ℝ) / 2) * (d : ℝ)⁻¹) := by ring
          _ = |C₃| * B * Wf d * t ^ (-(1 : ℝ) / 2) := by
              rw [hpow, hWfs d hd1 hsm]; ring
      · rw [hh₁n d hsm]; simp only [zero_mul]
        exact mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) hB0) (hWf0 d))
          (Real.rpow_nonneg ht0.le _)
    calc |∑ d ∈ Finset.Icc 1 n, h₁ d * Ef d|
        ≤ ∑ d ∈ Finset.Icc 1 n, |h₁ d * Ef d| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Finset.Icc 1 n, |C₃| * B * Wf d * t ^ (-(1 : ℝ) / 2) :=
          Finset.sum_le_sum hterm
      _ = |C₃| * B * t ^ (-(1 : ℝ) / 2) * ∑ d ∈ Finset.Icc 1 n, Wf d := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun d _ => by ring)
      _ ≤ |C₃| * B * t ^ (-(1 : ℝ) / 2) * Winf := by
          apply mul_le_mul_of_nonneg_left _
            (mul_nonneg (mul_nonneg (abs_nonneg _) hB0) (Real.rpow_nonneg ht0.le _))
          rw [hWinf]
          exact hWsum.sum_le_tsum _ (fun i _ => hWf0 i)
      _ ≤ |C₃| * B * t ^ (-(1 : ℝ) / 3) * Winf := by
          have : t ^ (-(1 : ℝ) / 2) ≤ t ^ (-(1 : ℝ) / 3) :=
            Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
          have h4 : 0 ≤ |C₃| * B := mul_nonneg (abs_nonneg _) hB0
          nlinarith [mul_nonneg h4 hWinf0]
      _ = |C₃| * B * Winf * t ^ (-(1 : ℝ) / 3) := by ring
  rw [hH]
  exact final_alg κ' γ' S0 S1 (∑ d ∈ Finset.Icc 1 n, h₁ d) (∑ d ∈ Finset.Icc 1 n, h₁ d * Real.log d)
    (∑' i, h₁ (i + (n + 1))) (∑' i : ℕ, h₁ (i + (n + 1)) * Real.log ((i + (n + 1) : ℕ) : ℝ))
    (∑ d ∈ Finset.Icc 1 n, h₁ d * Ef d) _ (Real.log t) (t ^ (-(1 : ℝ) / 3)) Winf B C₃
    rfl hS0split hS1split hlogt hτ0nn hτ1nn hτ0le hτ1le hlogτ hT1

private lemma main (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (ha : a ≠ 0) (hca : IsCoprime (c : ℤ) a)
    (k₁ : ℕ) (hk₁ : 1 ≤ k₁) (r : ℤ) (hr : IsCoprime r (k₁ : ℤ)) :
    ∃ κ γ C : ℝ, 0 < κ ∧
      -- (a)
      (∀ d : ℕ, 1 ≤ d →
        (0 < hWeight c a k₁ r d → ∃ t : ℤ, IsCoprime t (Nat.lcm d k₁ : ℤ) ∧
          ∀ p : ℕ, p.Prime → (|a| + c + k₁ : ℤ) < p →
            (((p : ℤ) ≡ r [ZMOD k₁] ∧ (d : ℤ) ∣ (c : ℤ) * p - a) ↔
              (p : ℤ) ≡ t [ZMOD (Nat.lcm d k₁)])) ∧
        (hWeight c a k₁ r d = 0 →
          ∀ p : ℕ, p.Prime → (|a| + c + k₁ : ℤ) < p → (p : ℤ) ≡ r [ZMOD k₁] →
            ¬ (d : ℤ) ∣ (c : ℤ) * p - a)) ∧
      -- (b)
      (∀ t : ℝ, 1 ≤ t →
        |(∑ d ∈ Finset.Icc 1 ⌊t⌋₊, hWeight c a k₁ r d) - (κ * Real.log t + γ)| ≤
          C * t ^ (-(1 : ℝ) / 3)) ∧
      -- (c)
      (∀ d : ℕ, 1 ≤ d → ∀ ℓ : ℕ, ℓ.Prime → ¬ ℓ ∣ ((c : ℤ) * a).natAbs * k₁ →
        hWeight c a k₁ r (ℓ * d) ≤ hWeight c a k₁ r d / ((ℓ : ℝ) - 1)) ∧
      -- (d)
      (∀ t : ℝ, 0 < t →
        ∑ d ∈ (Finset.Icc 1 ⌊5 * t⌋₊).filter (fun d : ℕ => t < d), hWeight c a k₁ r d ≤ C) ∧
      -- (e)
      (∀ U U' : ℝ, 1 ≤ U → U < U' → ∀ z : ℝ → ℝ, ContinuousOn z (Set.Icc U U') →
        BoundedVariationOn z (Set.Icc U U') →
        |(∑ n ∈ (Finset.Icc 1 ⌊U'⌋₊).filter (fun n : ℕ => U < n), z n * hWeight c a k₁ r n) -
            κ * ∫ t in U..U', z t / t| ≤
          C * (sSup ((fun t => |z t|) '' Set.Icc U U') +
            (eVariationOn z (Set.Icc U U')).toReal) * U ^ (-(1 : ℝ) / 3)) := by
  obtain ⟨κ, γ, Cb, hκ, hb⟩ := part_b c hc a ha k₁ hk₁ r
  obtain ⟨Cd, hd⟩ := part_d_abs (hWeight c a k₁ r) κ γ Cb
    (fun d => by
      rw [abs_of_nonneg (hW_nonneg c a k₁ r d)]
      exact hW_le_one c a k₁ r d) hb
  obtain ⟨Ce, he⟩ := partial_summation (hWeight c a k₁ r) κ γ Cb hb
  have hCb0 : 0 ≤ Cb := by
    have := le_trans (abs_nonneg _) (hb 1 le_rfl)
    simpa using this
  refine ⟨κ, γ, max Cb (max Cd Ce), hκ, ?_, ?_, ?_, ?_, ?_⟩
  · intro d hd1
    exact ⟨fun hpos => part_a_pos c hc a ha hca k₁ hk₁ r hr d hd1 hpos,
      fun hz => part_a_zero c hc a ha hca k₁ hk₁ r d hd1 hz⟩
  · intro t ht
    exact (hb t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (by linarith) _))
  · intro d hd1 ℓ hℓ hnd
    exact part_c c a k₁ hk₁ r d hd1 ℓ hℓ hnd
  · intro t ht
    exact (hd t ht).trans ((le_max_left Cd Ce).trans (le_max_right _ _))
  · intro U U' hU hUU' z hzc hzbv
    refine (he U U' hU hUU' z hzc hzbv).trans ?_
    have hM : 0 ≤ sSup ((fun t => |z t|) '' Set.Icc U U') := by
      apply Real.sSup_nonneg
      rintro _ ⟨t, _, rfl⟩
      exact abs_nonneg _
    have hV : 0 ≤ (eVariationOn z (Set.Icc U U')).toReal := ENNReal.toReal_nonneg
    have hX : 0 ≤ sSup ((fun t => |z t|) '' Set.Icc U U') +
        (eVariationOn z (Set.Icc U U')).toReal := add_nonneg hM hV
    have hU0 : 0 ≤ U ^ (-(1 : ℝ) / 3) := Real.rpow_nonneg (by linarith) _
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((le_max_right Cd Ce).trans (le_max_right Cb _)) hX) hU0

end P186H
end ABCarmichael

private theorem p186_h_weight_lemma_main (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (ha : a ≠ 0)
    (hca : IsCoprime (c : ℤ) a)
    (k₁ : ℕ) (hk₁ : 1 ≤ k₁) (r : ℤ) (hr : IsCoprime r (k₁ : ℤ)) :
    ∃ κ γ C : ℝ, 0 < κ ∧
      -- (a)
      (∀ d : ℕ, 1 ≤ d →
        (0 < ABCarmichael.hWeight c a k₁ r d → ∃ t : ℤ, IsCoprime t (Nat.lcm d k₁ : ℤ) ∧
          ∀ p : ℕ, p.Prime → (|a| + c + k₁ : ℤ) < p →
            (((p : ℤ) ≡ r [ZMOD k₁] ∧ (d : ℤ) ∣ (c : ℤ) * p - a) ↔
              (p : ℤ) ≡ t [ZMOD (Nat.lcm d k₁)])) ∧
        (ABCarmichael.hWeight c a k₁ r d = 0 →
          ∀ p : ℕ, p.Prime → (|a| + c + k₁ : ℤ) < p → (p : ℤ) ≡ r [ZMOD k₁] →
            ¬ (d : ℤ) ∣ (c : ℤ) * p - a)) ∧
      -- (b)
      (∀ t : ℝ, 1 ≤ t →
        |(∑ d ∈ Finset.Icc 1 ⌊t⌋₊, ABCarmichael.hWeight c a k₁ r d) - (κ * Real.log t + γ)| ≤
          C * t ^ (-(1 : ℝ) / 3)) ∧
      -- (c)
      (∀ d : ℕ, 1 ≤ d → ∀ ℓ : ℕ, ℓ.Prime → ¬ ℓ ∣ ((c : ℤ) * a).natAbs * k₁ →
        ABCarmichael.hWeight c a k₁ r (ℓ * d) ≤
          ABCarmichael.hWeight c a k₁ r d / ((ℓ : ℝ) - 1)) ∧
      -- (d)
      (∀ t : ℝ, 0 < t →
        ∑ d ∈ (Finset.Icc 1 ⌊5 * t⌋₊).filter (fun d : ℕ => t < d),
          ABCarmichael.hWeight c a k₁ r d ≤ C) ∧
      -- (e)
      (∀ U U' : ℝ, 1 ≤ U → U < U' → ∀ z : ℝ → ℝ, ContinuousOn z (Set.Icc U U') →
        BoundedVariationOn z (Set.Icc U U') →
        |(∑ n ∈ (Finset.Icc 1 ⌊U'⌋₊).filter (fun n : ℕ => U < n),
              z n * ABCarmichael.hWeight c a k₁ r n) -
            κ * ∫ t in U..U', z t / t| ≤
          C * (sSup ((fun t => |z t|) '' Set.Icc U U') +
            (eVariationOn z (Set.Icc U U')).toReal) * U ^ (-(1 : ℝ) / 3)) :=
  ABCarmichael.P186H.main c hc a ha hca k₁ hk₁ r hr

theorem _root_.P2MRelease.sol_ABCarmichael_h_weight_lemma (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (ha : a ≠ 0) (hca : IsCoprime (c : ℤ) a)
    (k₁ : ℕ) (hk₁ : 1 ≤ k₁) (r : ℤ) (hr : IsCoprime r (k₁ : ℤ)) :
    ∃ κ γ C : ℝ, 0 < κ ∧
      -- (a)
      (∀ d : ℕ, 1 ≤ d →
        (0 < ABCarmichael.hWeight c a k₁ r d → ∃ t : ℤ, IsCoprime t (Nat.lcm d k₁ : ℤ) ∧
          ∀ p : ℕ, p.Prime → (|a| + c + k₁ : ℤ) < p →
            (((p : ℤ) ≡ r [ZMOD k₁] ∧ (d : ℤ) ∣ (c : ℤ) * p - a) ↔
              (p : ℤ) ≡ t [ZMOD (Nat.lcm d k₁)])) ∧
        (ABCarmichael.hWeight c a k₁ r d = 0 →
          ∀ p : ℕ, p.Prime → (|a| + c + k₁ : ℤ) < p → (p : ℤ) ≡ r [ZMOD k₁] →
            ¬ (d : ℤ) ∣ (c : ℤ) * p - a)) ∧
      -- (b)
      (∀ t : ℝ, 1 ≤ t →
        |(∑ d ∈ Finset.Icc 1 ⌊t⌋₊, ABCarmichael.hWeight c a k₁ r d) - (κ * Real.log t + γ)| ≤
          C * t ^ (-(1 : ℝ) / 3)) ∧
      -- (c)
      (∀ d : ℕ, 1 ≤ d → ∀ ℓ : ℕ, ℓ.Prime → ¬ ℓ ∣ ((c : ℤ) * a).natAbs * k₁ →
        ABCarmichael.hWeight c a k₁ r (ℓ * d) ≤
          ABCarmichael.hWeight c a k₁ r d / ((ℓ : ℝ) - 1)) ∧
      -- (d)
      (∀ t : ℝ, 0 < t →
        ∑ d ∈ (Finset.Icc 1 ⌊5 * t⌋₊).filter (fun d : ℕ => t < d),
          ABCarmichael.hWeight c a k₁ r d ≤ C) ∧
      -- (e)
      (∀ U U' : ℝ, 1 ≤ U → U < U' → ∀ z : ℝ → ℝ, ContinuousOn z (Set.Icc U U') →
        BoundedVariationOn z (Set.Icc U U') →
        |(∑ n ∈ (Finset.Icc 1 ⌊U'⌋₊).filter (fun n : ℕ => U < n),
              z n * ABCarmichael.hWeight c a k₁ r n) -
            κ * ∫ t in U..U', z t / t| ≤
          C * (sSup ((fun t => |z t|) '' Set.Icc U U') +
            (eVariationOn z (Set.Icc U U')).toReal) * U ^ (-(1 : ℝ) / 3)) :=
  p186_h_weight_lemma_main c hc a ha hca k₁ hk₁ r hr
