/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ACarmichael.chernoff_binomial_tail`, Prove2Me theorem 17099cef-8751-5ddc-b2df-c97ee92c2bd7
  https://prove2.me/theorems/17099cef-8751-5ddc-b2df-c97ee92c2bd7
Submission 2aad5df4-c054-4870-b174-60cf9c8c67e8 by vincentmele,
  submitted 2026-12-22 15:33 UTC, accepted 2026-12-22 15:34 UTC.
Statement by vincentmele, published 2026-12-22 15:14 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-22 15:34 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ACarmichael_chernoff_binomial_tail`;
  5 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
open Real Filter
open scoped Topology


private lemma chern_log_lb (δ : ℝ) (hδ : 0 < δ) : 2 * δ / (2 + δ) ≤ Real.log (1 + δ) := by
  have h := Real.hasSum_log_one_add_inv (a := δ⁻¹) (inv_pos.mpr hδ)
  rw [inv_inv] at h
  have h0 := le_hasSum h 0 (fun i _ => by positivity)
  have e : (1 : ℝ) / (2 * δ⁻¹ + 1) = δ / (2 + δ) := by
    field_simp
  simp only [e] at h0
  simp at h0
  have : 2 * (δ / (2 + δ)) = 2 * δ / (2 + δ) := by ring
  linarith

private lemma chern_upper_exp (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    δ - (1 + δ) * Real.log (1 + δ) ≤ -(δ ^ 2 / 3) := by
  have h := chern_log_lb δ hδ0
  have h2 : (1 + δ) * (2 * δ / (2 + δ)) ≤ (1 + δ) * Real.log (1 + δ) :=
    mul_le_mul_of_nonneg_left h (by linarith)
  have h3 : δ + δ ^ 2 / 3 ≤ (1 + δ) * (2 * δ / (2 + δ)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg hδ0.le (sub_nonneg.mpr hδ1)]
  linarith

private lemma chern_exp_neg (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    Real.exp (-δ) ≤ 1 - δ + 2 / 3 * δ ^ 2 := by
  have hb := Real.exp_bound (x := -δ) (by rw [abs_neg, abs_of_nonneg hδ0]; exact hδ1) (n := 4) (by norm_num)
  rw [abs_neg, abs_of_nonneg hδ0] at hb
  have := (abs_le.mp hb).2
  simp [Finset.sum_range_succ, Nat.factorial] at this
  norm_num at this
  nlinarith [pow_nonneg hδ0 2, pow_nonneg hδ0 3, pow_nonneg hδ0 4, mul_nonneg (pow_nonneg hδ0 3) (sub_nonneg.mpr hδ1)]


private lemma chern_mgf (n m : ℕ) (hm : 0 < m) (hmn : m ≤ n) (x : ℝ) (hx : 0 ≤ x) :
    ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * ((m : ℝ) / n) ^ j * (1 - (m : ℝ) / n) ^ (n - j) * x ^ j
      ≤ Real.exp (m * (x - 1)) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le hm hmn
  have hp0 : 0 ≤ (m : ℝ) / n := by positivity
  have hp1 : (m : ℝ) / n ≤ 1 := by
    rw [div_le_one hn]; exact_mod_cast hmn
  have hq : 0 ≤ 1 - (m : ℝ) / n := by linarith
  have e : ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * ((m : ℝ) / n) ^ j * (1 - (m : ℝ) / n) ^ (n - j) * x ^ j
      = ((m : ℝ) / n * x + (1 - (m : ℝ) / n)) ^ n := by
    rw [add_pow]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [mul_pow]; ring
  rw [e]
  have h1 : (m : ℝ) / n * x + (1 - (m : ℝ) / n) ≤ Real.exp ((m : ℝ) / n * (x - 1)) := by
    have := Real.add_one_le_exp ((m : ℝ) / n * (x - 1))
    linarith
  have h0 : 0 ≤ (m : ℝ) / n * x + (1 - (m : ℝ) / n) := by positivity
  calc _ ≤ Real.exp ((m : ℝ) / n * (x - 1)) ^ n := pow_le_pow_left₀ h0 h1 n
    _ = Real.exp (m * (x - 1)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp

private lemma chern_tail (n m : ℕ) (hm : 0 < m) (hmn : m ≤ n) (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (P : ℕ → Prop) [DecidablePred P] (h : ∀ j, P j → 1 ≤ y * x ^ j) :
    ∑ j ∈ (Finset.range (n + 1)).filter P,
        (n.choose j : ℝ) * ((m : ℝ) / n) ^ j * (1 - (m : ℝ) / n) ^ (n - j)
      ≤ y * Real.exp (m * (x - 1)) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le hm hmn
  have hp0 : 0 ≤ (m : ℝ) / n := by positivity
  have hp1 : (m : ℝ) / n ≤ 1 := by
    rw [div_le_one hn]; exact_mod_cast hmn
  have hq : 0 ≤ 1 - (m : ℝ) / n := by linarith
  have hw : ∀ j, 0 ≤ (n.choose j : ℝ) * ((m : ℝ) / n) ^ j * (1 - (m : ℝ) / n) ^ (n - j) := by
    intro j; positivity
  calc _ ≤ ∑ j ∈ (Finset.range (n + 1)).filter P,
        (n.choose j : ℝ) * ((m : ℝ) / n) ^ j * (1 - (m : ℝ) / n) ^ (n - j) * (y * x ^ j) := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        have := h j (Finset.mem_filter.mp hj).2
        nlinarith [hw j]
    _ ≤ ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * ((m : ℝ) / n) ^ j * (1 - (m : ℝ) / n) ^ (n - j) * (y * x ^ j) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j _ _ => ?_)
        have := hw j
        positivity
    _ = y * ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * ((m : ℝ) / n) ^ j * (1 - (m : ℝ) / n) ^ (n - j) * x ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        ring
    _ ≤ y * Real.exp (m * (x - 1)) :=
        mul_le_mul_of_nonneg_left (chern_mgf n m hm hmn x hx.le) hy.le

theorem _root_.P2MRelease.sol_ACarmichael_chernoff_binomial_tail (n m : ℕ) (δ : ℝ) (hm : 0 < m) (hmn : m ≤ n)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∑ j ∈ (Finset.range (n + 1)).filter (fun j : ℕ => δ * m < |(j : ℝ) - m|),
        (n.choose j : ℝ) * ((m : ℝ) / n) ^ j * (1 - (m : ℝ) / n) ^ (n - j)
      ≤ 2 * Real.exp (-(δ ^ 2 * m / 3)) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le hm hmn
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hp0 : 0 ≤ (m : ℝ) / n := by positivity
  have hp1 : (m : ℝ) / n ≤ 1 := by
    rw [div_le_one hn]; exact_mod_cast hmn
  have hq : 0 ≤ 1 - (m : ℝ) / n := by linarith
  have hw : ∀ j : ℕ, 0 ≤ (n.choose j : ℝ) * ((m : ℝ) / n) ^ j * (1 - (m : ℝ) / n) ^ (n - j) := by
    intro j; positivity
  -- upper tail
  have hU : ∑ j ∈ (Finset.range (n + 1)).filter (fun j : ℕ => (1 + δ) * m < (j : ℝ)),
        (n.choose j : ℝ) * ((m : ℝ) / n) ^ j * (1 - (m : ℝ) / n) ^ (n - j)
      ≤ Real.exp (-(δ ^ 2 * m / 3)) := by
    have hx : (0 : ℝ) < 1 + δ := by linarith
    have hL : Real.exp (Real.log (1 + δ)) = 1 + δ := Real.exp_log hx
    have hL0 : 0 ≤ Real.log (1 + δ) := Real.log_nonneg (by linarith)
    refine (chern_tail n m hm hmn (1 + δ) (Real.exp (-(Real.log (1 + δ) * ((1 + δ) * m)))) hx
      (Real.exp_pos _) _ ?_).trans ?_
    · intro j hj
      have e : Real.exp (-(Real.log (1 + δ) * ((1 + δ) * m))) * (1 + δ) ^ j
          = Real.exp (Real.log (1 + δ) * ((j : ℝ) - (1 + δ) * m)) := by
        rw [← hL, ← Real.exp_nat_mul, ← Real.exp_add, hL]
        congr 1; ring
      rw [e]
      exact Real.one_le_exp (mul_nonneg hL0 (by linarith))
    · rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have := chern_upper_exp δ hδ0 hδ1
      have h2 := mul_le_mul_of_nonneg_left this hmR.le
      nlinarith
  -- lower tail
  have hLw : ∑ j ∈ (Finset.range (n + 1)).filter (fun j : ℕ => (j : ℝ) < (1 - δ) * m),
        (n.choose j : ℝ) * ((m : ℝ) / n) ^ j * (1 - (m : ℝ) / n) ^ (n - j)
      ≤ Real.exp (-(δ ^ 2 * m / 3)) := by
    refine (chern_tail n m hm hmn (Real.exp (-δ)) (Real.exp (δ * ((1 - δ) * m))) (Real.exp_pos _)
      (Real.exp_pos _) _ ?_).trans ?_
    · intro j hj
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.one_le_exp
      nlinarith
    · rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have := chern_exp_neg δ hδ0.le hδ1
      have h2 := mul_le_mul_of_nonneg_left (show δ * (1 - δ) + (Real.exp (-δ) - 1) ≤ -(δ ^ 2 / 3) by nlinarith) hmR.le
      nlinarith
  -- combine
  have hsplit : ∑ j ∈ (Finset.range (n + 1)).filter (fun j : ℕ => δ * m < |(j : ℝ) - m|),
        (n.choose j : ℝ) * ((m : ℝ) / n) ^ j * (1 - (m : ℝ) / n) ^ (n - j)
      ≤ ∑ j ∈ (Finset.range (n + 1)).filter (fun j : ℕ => (1 + δ) * m < (j : ℝ)),
        (n.choose j : ℝ) * ((m : ℝ) / n) ^ j * (1 - (m : ℝ) / n) ^ (n - j)
      + ∑ j ∈ (Finset.range (n + 1)).filter (fun j : ℕ => (j : ℝ) < (1 - δ) * m),
        (n.choose j : ℝ) * ((m : ℝ) / n) ^ j * (1 - (m : ℝ) / n) ^ (n - j) := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun j _ => ?_)
    have := hw j
    by_cases h : δ * m < |(j : ℝ) - m|
    · rw [if_pos h]
      rcases lt_abs.mp h with h1 | h1
      · rw [if_pos (by linarith)]
        split_ifs <;> linarith
      · rw [if_pos (by linarith : (j : ℝ) < (1 - δ) * m)]
        split_ifs <;> linarith
    · rw [if_neg h]
      split_ifs <;> linarith
  linarith
