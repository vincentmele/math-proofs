/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.lemma_7_1_ksubset`, Prove2Me theorem 0f988f63-d17b-5e29-9bc2-44ff90b4935f
  https://prove2.me/theorems/0f988f63-d17b-5e29-9bc2-44ff90b4935f
Submission 26847b02-1173-4219-be76-1ad70ac067ef by vincentmele,
  submitted 2026-12-28 01:18 UTC, accepted 2026-12-28 01:19 UTC.
Statement by vincentmele, published 2026-12-27 18:46 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-28 01:19 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_lemma_7_1_ksubset`;
  7 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

/-- Pair counts in `powersetCard k`. -/
private theorem p246d_count {n k : ℕ} (hk : 1 ≤ k) (i j : Fin n) :
    ((((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S => i ∈ S ∧ j ∈ S)).card)
      = if i = j then Nat.choose (n - 1) (k - 1) else if 2 ≤ k then Nat.choose (n - 2) (k - 2) else 0 := by
  by_cases hij : i = j
  · subst hij
    have : ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S => i ∈ S ∧ i ∈ S)
        = ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S => {i} ⊆ S) := by
      apply Finset.filter_congr; intro S _; simp
    rw [this, Finset.card_filter_powersetCard_subset {i} Finset.univ k (Finset.subset_univ _)
      (by simpa using hk)]
    simp
  · rw [if_neg hij]
    have : ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S => i ∈ S ∧ j ∈ S)
        = ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S => {i, j} ⊆ S) := by
      apply Finset.filter_congr; intro S _; simp [Finset.insert_subset_iff]
    rw [this]
    by_cases h2 : 2 ≤ k
    · rw [if_pos h2, Finset.card_filter_powersetCard_subset {i, j} Finset.univ k (Finset.subset_univ _)
        (by rw [Finset.card_pair hij]; exact h2)]
      simp [Finset.card_pair hij]
    · rw [if_neg h2, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro S hS hsub
      have hc := (Finset.mem_powersetCard.1 hS).2
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hij] at this
      omega

private theorem p246d_sum_mem_ite {n : ℕ} (S : Finset (Fin n)) (f : Fin n → ℝ) :
    ∑ i ∈ S, f i = ∑ i, if i ∈ S then f i else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext; simp

/-- Second moment of the sum over a uniformly random `k`-subset (the `E X²` computation). -/
private theorem p246d_second_moment {n k : ℕ} (hk : 1 ≤ k) (w : Fin n → ℝ) (hw : ∑ i, w i = 0) :
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, (∑ i ∈ S, w i) ^ 2
      ≤ (Nat.choose (n - 1) (k - 1) : ℝ) * ∑ i, w i ^ 2 := by
  set P := (Finset.univ : Finset (Fin n)).powersetCard k with hP
  set N1 : ℝ := (Nat.choose (n - 1) (k - 1) : ℝ) with hN1
  set c2 : ℝ := (if 2 ≤ k then (Nat.choose (n - 2) (k - 2) : ℝ) else 0) with hc2
  have hc2nn : 0 ≤ c2 := by rw [hc2]; split_ifs <;> positivity
  have h1 : ∀ S ∈ P, (∑ i ∈ S, w i) ^ 2 = ∑ i, ∑ j, if i ∈ S ∧ j ∈ S then w i * w j else 0 := by
    intro S _
    rw [sq, Finset.sum_mul_sum, p246d_sum_mem_ite S]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S
    · simp only [hi, if_true, true_and]
      exact p246d_sum_mem_ite S (fun j => w i * w j)
    · simp [hi]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ i : Fin n, ∑ S ∈ P, ∑ j, (if i ∈ S ∧ j ∈ S then w i * w j else 0)
      = ∑ j, ((if i = j then N1 else c2) * (w i * w j)) := by
    intro i
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, p246d_count hk i j]
    by_cases hij : i = j
    · simp [hij, hN1]
    · simp [hij, hc2]
  rw [Finset.sum_congr rfl fun i _ => h2 i]
  have h3 : ∀ i j : Fin n, (if i = j then N1 else c2) * (w i * w j)
      = c2 * (w i * w j) + (if i = j then (N1 - c2) * (w i * w j) else 0) := by
    intro i j
    by_cases hij : i = j <;> simp [hij] <;> ring
  simp only [h3, Finset.sum_add_distrib]
  have h4 : ∑ i, ∑ j, c2 * (w i * w j) = 0 := by
    have : ∑ i, ∑ j, c2 * (w i * w j) = c2 * ((∑ i, w i) * (∑ j, w j)) := by
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    rw [this, hw]; simp
  have h5 : ∑ i, ∑ j, (if i = j then (N1 - c2) * (w i * w j) else 0) = (N1 - c2) * ∑ i, w i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]; ring
  rw [h4, h5]
  have : 0 ≤ ∑ i, w i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  nlinarith

private theorem p246d_ephase_exp (a : ℝ) :
    ephase a = Complex.exp (((2 * Real.pi * a : ℝ) : ℂ) * Complex.I) := by
  unfold ephase; congr 1; push_cast; ring

private theorem p246d_ephase_add (a b : ℝ) : ephase (a + b) = ephase a * ephase b := by
  unfold ephase; rw [← Complex.exp_add]; congr 1; push_cast; ring

private theorem p246d_ephase_norm (a : ℝ) : ‖ephase a‖ = 1 := by
  rw [p246d_ephase_exp]; exact Complex.norm_exp_ofReal_mul_I _

private theorem p246d_ephase_re (a : ℝ) : (ephase a).re = Real.cos (2 * Real.pi * a) := by
  rw [p246d_ephase_exp]; exact Complex.exp_ofReal_mul_I_re _

end LarsenShiftedCarmichael

open LarsenShiftedCarmichael in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_lemma_7_1_ksubset (n : ℕ) (u : Fin n → ℝ) (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (μ V : ℝ)
    (hμ : μ = (∑ i, u i) / n) (hV : V = (∑ i, (u i - μ) ^ 2) / n) :
    1 - 2 * Real.pi ^ 2 * k * V ≤
      ‖(∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ephase (∑ i ∈ S, u i)) /
        (((Finset.univ : Finset (Fin n)).powersetCard k).card : ℂ)‖ := by
  set P := (Finset.univ : Finset (Fin n)).powersetCard k with hP
  have hn : 1 ≤ n := le_trans hk hkn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hPcard : (P.card : ℝ) = (Nat.choose n k : ℝ) := by simp [hP]
  have hPpos : (0 : ℝ) < P.card := by
    have : P.Nonempty := Finset.powersetCard_nonempty.2 (by simpa using hkn)
    exact_mod_cast Finset.card_pos.2 this
  set w : Fin n → ℝ := fun i => u i - μ with hw_def
  have hw : ∑ i, w i = 0 := by
    simp only [hw_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [hμ]; field_simp; ring
  have hsq : ∑ i, w i ^ 2 = n * V := by
    have h : ∑ i, w i ^ 2 = ∑ i, (u i - μ) ^ 2 := rfl
    rw [h, hV]; field_simp
  have hXS : ∀ S ∈ P, ∑ i ∈ S, u i = k * μ + ∑ i ∈ S, w i := by
    intro S hS
    have hc := (Finset.mem_powersetCard.1 hS).2
    simp only [hw_def, Finset.sum_sub_distrib, Finset.sum_const, hc, nsmul_eq_mul]
    ring
  have e1 : ∑ S ∈ P, ephase (∑ i ∈ S, u i) = ephase (k * μ) * ∑ S ∈ P, ephase (∑ i ∈ S, w i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [hXS S hS, p246d_ephase_add]
  have hnorm : ‖∑ S ∈ P, ephase (∑ i ∈ S, u i)‖ = ‖∑ S ∈ P, ephase (∑ i ∈ S, w i)‖ := by
    rw [e1, norm_mul, p246d_ephase_norm, one_mul]
  have hre : ∑ S ∈ P, Real.cos (2 * Real.pi * ∑ i ∈ S, w i) ≤ ‖∑ S ∈ P, ephase (∑ i ∈ S, w i)‖ := by
    refine le_trans (le_of_eq ?_) (Complex.re_le_norm _)
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun S _ => (p246d_ephase_re _).symm
  have hcos : ∀ S ∈ P, 1 - 2 * Real.pi ^ 2 * (∑ i ∈ S, w i) ^ 2 ≤ Real.cos (2 * Real.pi * ∑ i ∈ S, w i) := by
    intro S _
    have := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * ∑ i ∈ S, w i)
    nlinarith
  have hmom := p246d_second_moment hk w hw
  have hch : (Nat.choose (n - 1) (k - 1) : ℝ) * n = (Nat.choose n k : ℝ) * k := by
    have := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
    have e1 : n - 1 + 1 = n := by omega
    have e2 : k - 1 + 1 = k := by omega
    rw [e1, e2] at this
    have h2 := congrArg (Nat.cast : ℕ → ℝ) this
    push_cast at h2
    linarith
  have hmom' : ∑ S ∈ P, (∑ i ∈ S, w i) ^ 2 ≤ k * V * P.card := by
    rw [hsq] at hmom
    rw [hPcard]
    calc _ ≤ (Nat.choose (n - 1) (k - 1) : ℝ) * (n * V) := hmom
      _ = ((Nat.choose (n - 1) (k - 1) : ℝ) * n) * V := by ring
      _ = _ := by rw [hch]; ring
  rw [norm_div, hnorm, Complex.norm_natCast, le_div_iff₀ hPpos]
  have hsum : ∑ S ∈ P, (1 - 2 * Real.pi ^ 2 * (∑ i ∈ S, w i) ^ 2)
      = P.card - 2 * Real.pi ^ 2 * ∑ S ∈ P, (∑ i ∈ S, w i) ^ 2 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; simp
  have h2 : ∑ S ∈ P, (1 - 2 * Real.pi ^ 2 * (∑ i ∈ S, w i) ^ 2) ≤ ∑ S ∈ P, Real.cos (2 * Real.pi * ∑ i ∈ S, w i) :=
    Finset.sum_le_sum hcos
  have hpi : 0 ≤ 2 * Real.pi ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left hmom' hpi
  nlinarith
