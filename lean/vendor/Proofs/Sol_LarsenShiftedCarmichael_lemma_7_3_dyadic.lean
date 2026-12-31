/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.lemma_7_3_dyadic`, Prove2Me theorem 9b99b788-7ae7-531e-9132-ecfc7b7b69fb
  https://prove2.me/theorems/9b99b788-7ae7-531e-9132-ecfc7b7b69fb
Submission 6592d5ca-e1fe-4e80-b1e0-608b2ac812bc by vincentmele,
  submitted 2026-12-28 01:20 UTC, accepted 2026-12-28 01:21 UTC.
Statement by vincentmele, published 2026-12-27 19:16 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-28 01:21 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_lemma_7_3_dyadic`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

/-- Pointwise dyadic bound: `v² ≤ 4⁻ᴶ + ∑_{j=1}^{J} 4·4⁻ʲ·[2⁻ʲ ≤ v]` for `0 ≤ v ≤ 1/2`. -/
private theorem p246d_pointwise (v : ℝ) (h0 : 0 ≤ v) (h1 : v ≤ 1 / 2) (J : ℕ) :
    v ^ 2 ≤ (1 / 4 : ℝ) ^ J +
      ∑ j ∈ Finset.Icc 1 J, 4 * (1 / 4 : ℝ) ^ j * (if ((1 : ℝ) / 2) ^ j ≤ v then 1 else 0) := by
  induction J with
  | zero =>
    rw [Finset.Icc_eq_empty (by norm_num), Finset.sum_empty, pow_zero]
    nlinarith
  | succ J ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hnn : 0 ≤ ∑ j ∈ Finset.Icc 1 J, 4 * (1 / 4 : ℝ) ^ j * (if ((1 : ℝ) / 2) ^ j ≤ v then 1 else 0) :=
      Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
    have hq : (1 / 4 : ℝ) ^ J = 4 * (1 / 4 : ℝ) ^ (J + 1) := by rw [pow_succ]; ring
    by_cases hv : ((1 : ℝ) / 2) ^ (J + 1) ≤ v
    · rw [if_pos hv]
      have : 0 ≤ (1 / 4 : ℝ) ^ (J + 1) := by positivity
      rw [hq] at ih
      linarith
    · rw [if_neg hv]
      push Not at hv
      have : v ^ 2 ≤ (1 / 4 : ℝ) ^ (J + 1) := by
        have h2 : v ^ 2 ≤ (((1 : ℝ) / 2) ^ (J + 1)) ^ 2 := pow_le_pow_left₀ h0 hv.le 2
        calc v ^ 2 ≤ (((1 : ℝ) / 2) ^ (J + 1)) ^ 2 := h2
          _ = (1 / 4 : ℝ) ^ (J + 1) := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have h3 : 0 ≤ (4 : ℝ) * (1 / 4) ^ (J + 1) * 0 := by simp
      linarith

end LarsenShiftedCarmichael

open LarsenShiftedCarmichael in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_lemma_7_3_dyadic {α : Type*} (Ω : Finset α) (v : α → ℝ)
    (hv : ∀ ω ∈ Ω, 0 ≤ v ω ∧ v ω ≤ 1 / 2) (V : ℝ) (hVdef : V = (∑ ω ∈ Ω, v ω ^ 2) / Ω.card)
    (hV : 0 < V) (J : ℕ) (hJ : J = ⌈Real.logb 4 (2 / V)⌉₊) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ J ∧
      V / (16 * (J : ℝ) ^ 2) ≤
        ((Ω.filter fun ω => ((1 : ℝ) / 2) ^ j ≤ v ω).card : ℝ) / Ω.card * (((1 : ℝ) / 2) ^ j) ^ 2 := by
  have hcard : 0 < (Ω.card : ℝ) := by
    rcases Nat.eq_zero_or_pos Ω.card with h | h
    · rw [hVdef, h] at hV; simp at hV
    · exact_mod_cast h
  have hsum : V * Ω.card = ∑ ω ∈ Ω, v ω ^ 2 := by rw [hVdef]; field_simp
  have hVle : V ≤ 1 / 4 := by
    have : ∑ ω ∈ Ω, v ω ^ 2 ≤ ∑ ω ∈ Ω, (1 / 4 : ℝ) := Finset.sum_le_sum fun ω hω => by
      obtain ⟨a, b⟩ := hv ω hω; nlinarith
    simp at this
    rw [hVdef, div_le_iff₀ hcard]; linarith
  -- 4^J ≥ 2/V
  have h4J : 2 / V ≤ (4 : ℝ) ^ J := by
    have h1 : Real.logb 4 (2 / V) ≤ (J : ℝ) := by rw [hJ]; exact Nat.le_ceil _
    have := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 4) (by positivity)).1 h1
    rwa [Real.rpow_natCast] at this
  have hJ1 : 1 ≤ J := by
    by_contra h
    have : J = 0 := by omega
    rw [this] at h4J
    simp at h4J
    rw [div_le_iff₀ hV] at h4J
    linarith
  have hsmall : (1 / 4 : ℝ) ^ J ≤ V / 2 := by
    rw [div_le_iff₀ hV] at h4J
    have h1 : (1 / 4 : ℝ) ^ J * 4 ^ J = 1 := by rw [← mul_pow]; norm_num
    have h2 : 0 ≤ (1 / 4 : ℝ) ^ J := by positivity
    nlinarith
  -- sum of 1/j^2
  have hinv : ∑ j ∈ Finset.Icc 1 J, ((j : ℝ) ^ 2)⁻¹ ≤ 2 := by
    have := sum_Ioo_inv_sq_le (α := ℝ) 0 (J + 1)
    have e : Finset.Ioo 0 (J + 1) = Finset.Icc 1 J := by ext; simp; omega
    rw [e] at this
    simpa using this
  -- main claim
  have key : ∃ j ∈ Finset.Icc 1 J, V / (4 * (j : ℝ) ^ 2) ≤
      4 * (1 / 4 : ℝ) ^ j * (((Ω.filter fun ω => ((1 : ℝ) / 2) ^ j ≤ v ω).card : ℝ) / Ω.card) := by
    by_contra hcon
    push Not at hcon
    have hpt : ∑ ω ∈ Ω, v ω ^ 2 ≤ ∑ ω ∈ Ω, ((1 / 4 : ℝ) ^ J +
        ∑ j ∈ Finset.Icc 1 J, 4 * (1 / 4 : ℝ) ^ j * (if ((1 : ℝ) / 2) ^ j ≤ v ω then 1 else 0)) :=
      Finset.sum_le_sum fun ω hω => p246d_pointwise (v ω) (hv ω hω).1 (hv ω hω).2 J
    rw [Finset.sum_add_distrib, Finset.sum_comm] at hpt
    simp only [Finset.sum_const, nsmul_eq_mul] at hpt
    have hrew : ∀ j ∈ Finset.Icc 1 J, ∑ ω ∈ Ω, 4 * (1 / 4 : ℝ) ^ j * (if ((1 : ℝ) / 2) ^ j ≤ v ω then 1 else 0)
        = 4 * (1 / 4 : ℝ) ^ j * ((Ω.filter fun ω => ((1 : ℝ) / 2) ^ j ≤ v ω).card : ℝ) := by
      intro j _
      rw [← Finset.mul_sum, Finset.sum_boole]
    rw [Finset.sum_congr rfl hrew] at hpt
    rw [← hsum] at hpt
    have hdiv : V ≤ (1 / 4 : ℝ) ^ J + ∑ j ∈ Finset.Icc 1 J,
        4 * (1 / 4 : ℝ) ^ j * (((Ω.filter fun ω => ((1 : ℝ) / 2) ^ j ≤ v ω).card : ℝ) / Ω.card) := by
      have : V * Ω.card ≤ Ω.card * ((1 / 4 : ℝ) ^ J + ∑ j ∈ Finset.Icc 1 J,
          4 * (1 / 4 : ℝ) ^ j * (((Ω.filter fun ω => ((1 : ℝ) / 2) ^ j ≤ v ω).card : ℝ) / Ω.card)) := by
        rw [mul_add, Finset.mul_sum]
        have : ∀ j ∈ Finset.Icc 1 J, (Ω.card : ℝ) * (4 * (1 / 4 : ℝ) ^ j * (((Ω.filter fun ω => ((1 : ℝ) / 2) ^ j ≤ v ω).card : ℝ) / Ω.card))
            = 4 * (1 / 4 : ℝ) ^ j * ((Ω.filter fun ω => ((1 : ℝ) / 2) ^ j ≤ v ω).card : ℝ) := by
          intro j _; field_simp
        rw [Finset.sum_congr rfl this]
        linarith
      exact le_of_mul_le_mul_left (by linarith) hcard
    have hlt : ∑ j ∈ Finset.Icc 1 J, 4 * (1 / 4 : ℝ) ^ j * (((Ω.filter fun ω => ((1 : ℝ) / 2) ^ j ≤ v ω).card : ℝ) / Ω.card)
        < ∑ j ∈ Finset.Icc 1 J, V / 4 * ((j : ℝ) ^ 2)⁻¹ := by
      apply Finset.sum_lt_sum_of_nonempty ⟨1, by simp; omega⟩
      intro j hj
      have := hcon j hj
      have hj0 : (0 : ℝ) < j := by
        have := (Finset.mem_Icc.1 hj).1; exact_mod_cast this
      calc _ < V / (4 * (j : ℝ) ^ 2) := this
        _ = V / 4 * ((j : ℝ) ^ 2)⁻¹ := by field_simp
    rw [← Finset.mul_sum] at hlt
    have : V / 4 * ∑ j ∈ Finset.Icc 1 J, ((j : ℝ) ^ 2)⁻¹ ≤ V / 4 * 2 :=
      mul_le_mul_of_nonneg_left hinv (by positivity)
    linarith
  obtain ⟨j, hj, hjb⟩ := key
  obtain ⟨hj1, hjJ⟩ := Finset.mem_Icc.1 hj
  refine ⟨j, hj1, hjJ, ?_⟩
  have hjR : (j : ℝ) ≤ J := by exact_mod_cast hjJ
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have hf : (((1 : ℝ) / 2) ^ j) ^ 2 = (1 / 4 : ℝ) ^ j := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [hf]
  have h16 : V / (16 * (J : ℝ) ^ 2) ≤ V / (16 * (j : ℝ) ^ 2) := by
    apply div_le_div_of_nonneg_left hV.le (by positivity)
    have : (j : ℝ) ^ 2 ≤ (J : ℝ) ^ 2 := pow_le_pow_left₀ hj0.le hjR 2
    linarith
  refine h16.trans ?_
  calc V / (16 * (j : ℝ) ^ 2) = V / (4 * (j : ℝ) ^ 2) / 4 := by field_simp; ring
    _ ≤ 4 * (1 / 4 : ℝ) ^ j * (((Ω.filter fun ω => ((1 : ℝ) / 2) ^ j ≤ v ω).card : ℝ) / Ω.card) / 4 := by
        gcongr
    _ = _ := by ring
