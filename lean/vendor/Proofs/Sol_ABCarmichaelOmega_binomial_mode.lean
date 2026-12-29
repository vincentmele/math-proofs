/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichaelOmega.binomial_mode`, Prove2Me theorem 03a1c384-65fc-5b92-9bc5-e564e3cde038
  https://prove2.me/theorems/03a1c384-65fc-5b92-9bc5-e564e3cde038
Submission b9681eba-cab7-44c2-af2d-29b9c50b4e65 by vincentmele,
  submitted 2026-12-25 00:40 UTC, accepted 2026-12-25 00:41 UTC.
Statement by vincentmele, published 2026-12-25 00:26 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-25 00:41 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichaelOmega_binomial_mode`;
  8 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
open ABCarmichael

/-- The binomial weight `C(n,j) ρ^j (1-ρ)^(n-j)`. -/
private noncomputable def bmF (n : ℕ) (ρ : ℝ) (j : ℕ) : ℝ :=
  (n.choose j : ℝ) * ρ ^ j * (1 - ρ) ^ (n - j)

private lemma bmF_nonneg (n : ℕ) (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (j : ℕ) : 0 ≤ bmF n ρ j := by
  unfold bmF
  have : 0 ≤ 1 - ρ := by linarith
  positivity

/-- The ratio of consecutive weights. -/
private lemma bmF_ratio (n j : ℕ) (ρ : ℝ) (hj : j < n) :
    bmF n ρ (j + 1) * ((j + 1) * (1 - ρ)) = bmF n ρ j * ((n - j) * ρ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = j + 1 + k := ⟨n - (j + 1), by omega⟩
  have h := Nat.choose_succ_right_eq (j + 1 + k) j
  have h' : ((j + 1 + k).choose (j + 1) : ℝ) * ((j : ℝ) + 1) =
      ((j + 1 + k).choose j : ℝ) * ((k : ℝ) + 1) := by
    have := congrArg (fun x : ℕ => (x : ℝ)) h
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at this
    rw [this]
    have e : j + 1 + k - j = k + 1 := by omega
    rw [e]; push_cast; ring
  unfold bmF
  have e1 : j + 1 + k - (j + 1) = k := by omega
  have e2 : j + 1 + k - j = k + 1 := by omega
  rw [e1, e2]
  push_cast
  linear_combination (ρ ^ (j + 1) * (1 - ρ) ^ (k + 1)) * h'

private lemma bmF_sum (n : ℕ) (ρ : ℝ) : ∑ j ∈ Finset.range (n + 1), bmF n ρ j = 1 := by
  have := congrArg (Polynomial.eval ρ) (bernsteinPolynomial.sum ℝ n)
  simpa [bernsteinPolynomial, Polynomial.eval_finset_sum, bmF] using this

private lemma bmF_var (n : ℕ) (ρ : ℝ) :
    ∑ j ∈ Finset.range (n + 1), ((n : ℝ) * ρ - j) ^ 2 * bmF n ρ j = n * ρ * (1 - ρ) := by
  have := congrArg (Polynomial.eval ρ) (bernsteinPolynomial.variance ℝ n)
  simpa [bernsteinPolynomial, Polynomial.eval_finset_sum, bmF] using this

private lemma bmF_diff (n m j : ℕ) (hn : 0 < n) :
    ((n : ℝ) - j) * ((m : ℝ) / n) - ((j : ℝ) + 1) * (1 - (m : ℝ) / n) =
      ((n : ℝ) * ((m : ℝ) - j - 1) + m) / n := by
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- `m` is a mode. -/
private lemma bmF_mode (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) (j : ℕ) (hj : j ≤ n) :
    bmF n ((m : ℝ) / n) j ≤ bmF n ((m : ℝ) / n) m := by
  have hn : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmnR : (m : ℝ) < n := by exact_mod_cast hmn
  have hρ0 : 0 < (m : ℝ) / n := by positivity
  have hρ1 : (m : ℝ) / n < 1 := by rw [div_lt_one hnR]; exact hmnR
  have hnn := bmF_nonneg n ((m : ℝ) / n) hρ0.le hρ1.le
  -- going up to m
  have up : ∀ j, j < m → bmF n ((m : ℝ) / n) j ≤ bmF n ((m : ℝ) / n) (j + 1) := by
    intro j hjm
    have hjn : j < n := by omega
    have hr := bmF_ratio n j ((m : ℝ) / n) hjn
    have hd := bmF_diff n m j hn
    have hjmR : (j : ℝ) + 1 ≤ m := by exact_mod_cast hjm
    have hpos : 0 ≤ ((n : ℝ) * ((m : ℝ) - j - 1) + m) / n := by
      apply div_nonneg _ hnR.le
      nlinarith [mul_nonneg hnR.le (sub_nonneg.mpr hjmR)]
    have hc : ((j : ℝ) + 1) * (1 - (m : ℝ) / n) ≤ ((n : ℝ) - j) * ((m : ℝ) / n) := by linarith
    have hc0 : 0 < ((j : ℝ) + 1) * (1 - (m : ℝ) / n) := by
      have : 0 < 1 - (m : ℝ) / n := by linarith
      positivity
    have := mul_le_mul_of_nonneg_left hc (hnn j)
    refine le_of_mul_le_mul_right ?_ hc0
    linarith
  have down : ∀ j, m ≤ j → j < n → bmF n ((m : ℝ) / n) (j + 1) ≤ bmF n ((m : ℝ) / n) j := by
    intro j hjm hjn
    have hr := bmF_ratio n j ((m : ℝ) / n) hjn
    have hd := bmF_diff n m j hn
    have hjmR : (m : ℝ) ≤ j := by exact_mod_cast hjm
    have hneg : ((n : ℝ) * ((m : ℝ) - j - 1) + m) / n ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ hnR.le
      nlinarith [mul_nonneg hnR.le (sub_nonneg.mpr hjmR)]
    have hc : ((n : ℝ) - j) * ((m : ℝ) / n) ≤ ((j : ℝ) + 1) * (1 - (m : ℝ) / n) := by linarith
    have hc0 : 0 < ((j : ℝ) + 1) * (1 - (m : ℝ) / n) := by
      have : 0 < 1 - (m : ℝ) / n := by linarith
      positivity
    have := mul_le_mul_of_nonneg_left hc (hnn j)
    refine le_of_mul_le_mul_right ?_ hc0
    linarith
  rcases le_total j m with h | h
  · have key : ∀ k, k ≤ m → bmF n ((m : ℝ) / n) (m - k) ≤ bmF n ((m : ℝ) / n) m := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have h1 := up (m - (k + 1)) (by omega)
        have h2 : m - (k + 1) + 1 = m - k := by omega
        rw [h2] at h1
        exact h1.trans (ih (by omega))
    have := key (m - j) (by omega)
    rwa [show m - (m - j) = j by omega] at this
  · have key : ∀ k, m + k ≤ n → bmF n ((m : ℝ) / n) (m + k) ≤ bmF n ((m : ℝ) / n) m := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have h1 := down (m + k) (by omega) (by omega)
        exact h1.trans (ih (by omega))
    have := key (j - m) (by omega)
    rwa [show m + (j - m) = j by omega] at this

/-- Number of integers within `2 √m` of `m`. -/
private lemma bm_card (n m : ℕ) (hm : 1 ≤ m) :
    (((Finset.range (n + 1)).filter (fun j : ℕ => ((j : ℝ) - m) ^ 2 < 4 * m)).card : ℝ)
      ≤ 5 * Real.sqrt m := by
  set t := ⌊2 * Real.sqrt m⌋₊ with ht
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hs1 : 1 ≤ Real.sqrt m := by
    rw [Real.one_le_sqrt]; exact hmR
  have hsq : Real.sqrt m ^ 2 = m := Real.sq_sqrt (by positivity)
  have ht1 : (t : ℝ) ≤ 2 * Real.sqrt m := Nat.floor_le (by positivity)
  have ht2 : 2 * Real.sqrt m < t + 1 := Nat.lt_floor_add_one _
  have hsub : (Finset.range (n + 1)).filter (fun j : ℕ => ((j : ℝ) - m) ^ 2 < 4 * m)
      ⊆ Finset.Icc (m - t) (m + t) := by
    intro j hj
    rw [Finset.mem_filter] at hj
    have hj2 := hj.2
    have habs : |(j : ℝ) - m| < 2 * Real.sqrt m := by
      apply abs_lt_of_sq_lt_sq _ (by positivity)
      nlinarith
    rw [abs_lt] at habs
    rw [Finset.mem_Icc]
    constructor
    · by_contra hc
      have : j + t + 1 ≤ m := by omega
      have h' : ((j : ℝ) + t + 1) ≤ m := by exact_mod_cast this
      linarith [habs.1]
    · by_contra hc
      have : m + t + 1 ≤ j := by omega
      have h' : ((m : ℝ) + t + 1) ≤ j := by exact_mod_cast this
      linarith [habs.2]
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hc
  have hc2 : (Finset.filter (fun j : ℕ => ((j : ℝ) - m) ^ 2 < 4 * m) (Finset.range (n + 1))).card
      ≤ 2 * t + 1 := by omega
  have hc3 : ((Finset.filter (fun j : ℕ => ((j : ℝ) - m) ^ 2 < 4 * m)
      (Finset.range (n + 1))).card : ℝ) ≤ 2 * t + 1 := by exact_mod_cast hc2
  linarith

theorem _root_.P2MRelease.sol_ABCarmichaelOmega_binomial_mode (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) :
    3 / (20 * Real.sqrt m) ≤
      (n.choose m : ℝ) * ((m : ℝ) / n) ^ m * (1 - (m : ℝ) / n) ^ (n - m) := by
  have hn : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith
  have hmnR : (m : ℝ) < n := by exact_mod_cast hmn
  have hρ0 : 0 < (m : ℝ) / n := by positivity
  have hρ1 : (m : ℝ) / n < 1 := by rw [div_lt_one hnR]; exact hmnR
  have hnm : (n : ℝ) * ((m : ℝ) / n) = m := by field_simp
  change 3 / (20 * Real.sqrt m) ≤ bmF n ((m : ℝ) / n) m
  set f := bmF n ((m : ℝ) / n) with hf
  have hnn : ∀ j, 0 ≤ f j := bmF_nonneg n _ hρ0.le hρ1.le
  set S := Finset.range (n + 1) with hS
  set J := S.filter (fun j : ℕ => ((j : ℝ) - m) ^ 2 < 4 * m) with hJ
  have h1 : ∑ j ∈ S, f j = 1 := bmF_sum n _
  have h2 : ∑ j ∈ S, ((j : ℝ) - m) ^ 2 * f j ≤ m := by
    have := bmF_var n ((m : ℝ) / n)
    rw [hnm] at this
    have e : ∑ j ∈ S, ((j : ℝ) - m) ^ 2 * f j = ∑ j ∈ S, ((m : ℝ) - j) ^ 2 * f j :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [e, this]
    have : 0 ≤ (m : ℝ) / n := hρ0.le
    nlinarith
  have h3 : ∑ j ∈ S.filter (fun j : ℕ => ¬ (((j : ℝ) - m) ^ 2 < 4 * m)), f j ≤ 1 / 4 := by
    have hle : ∑ j ∈ S.filter (fun j : ℕ => ¬ (((j : ℝ) - m) ^ 2 < 4 * m)), (4 * m) * f j ≤
        ∑ j ∈ S.filter (fun j : ℕ => ¬ (((j : ℝ) - m) ^ 2 < 4 * m)), ((j : ℝ) - m) ^ 2 * f j := by
      apply Finset.sum_le_sum
      intro j hj
      rw [Finset.mem_filter] at hj
      exact mul_le_mul_of_nonneg_right (not_lt.mp hj.2) (hnn j)
    have hle2 : ∑ j ∈ S.filter (fun j : ℕ => ¬ (((j : ℝ) - m) ^ 2 < 4 * m)),
        ((j : ℝ) - m) ^ 2 * f j ≤ ∑ j ∈ S, ((j : ℝ) - m) ^ 2 * f j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun j _ _ => mul_nonneg (sq_nonneg _) (hnn j))
    rw [← Finset.mul_sum] at hle
    have : (4 * (m : ℝ)) * ∑ j ∈ S.filter (fun j : ℕ => ¬ (((j : ℝ) - m) ^ 2 < 4 * m)), f j ≤ m := by
      linarith
    have h4m : (0 : ℝ) < 4 * m := by positivity
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
    nlinarith
  have h4 : 3 / 4 ≤ ∑ j ∈ J, f j := by
    have := Finset.sum_filter_add_sum_filter_not S (fun j : ℕ => ((j : ℝ) - m) ^ 2 < 4 * m) f
    linarith
  have h5 : ∑ j ∈ J, f j ≤ (J.card : ℝ) * f m := by
    have := Finset.sum_le_card_nsmul J f (f m) (fun j hj => by
      rw [hJ, Finset.mem_filter, hS, Finset.mem_range] at hj
      exact bmF_mode n m hm hmn j (by omega))
    simpa using this
  have h6 : (J.card : ℝ) ≤ 5 * Real.sqrt m := bm_card n m hm
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.mpr hmpos
  rw [div_le_iff₀ (by positivity)]
  have hfm : 0 ≤ f m := hnn m
  nlinarith [mul_le_mul_of_nonneg_right h6 hfm]
