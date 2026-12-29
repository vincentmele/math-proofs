/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.p245f_n2_sums`, Prove2Me theorem 14790109-903b-5ad5-8612-9664a3f0bc0e
  https://prove2.me/theorems/14790109-903b-5ad5-8612-9664a3f0bc0e
Submission 92cad135-96e5-4bad-85c6-51625375a505 by vincentmele,
  submitted 2026-12-27 02:05 UTC, accepted 2026-12-27 02:08 UTC.
Statement by vincentmele, published 2026-12-27 01:32 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 02:08 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_p245f_n2_sums`;
  18 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import Theorems.Thm_L2MinusVanishing_lemma_4_6_bt_sum

open L2MinusVanishing Filter Topology

namespace P245FSums

/-- one step of the telescoping bound -/
private lemma tele_step (a : ℝ) (m : ℝ) (hm : 2 ≤ m) :
    (a + Real.log m) / (m * (m - 1)) ≤
      (a + 2 + Real.log (m - 1)) / (m - 1) - (a + 2 + Real.log m) / m := by
  have hu : 1 ≤ m - 1 := by linarith
  have hu0 : 0 < m - 1 := by linarith
  have hm0 : 0 < m := by linarith
  have hlog : Real.log m - Real.log (m - 1) ≤ 1 / (m - 1) := by
    have := Real.log_le_sub_one_of_pos (show 0 < m / (m - 1) by positivity)
    rw [Real.log_div hm0.ne' hu0.ne'] at this
    have e : m / (m - 1) - 1 = 1 / (m - 1) := by field_simp; ring
    linarith
  have h2 : m * (Real.log m - Real.log (m - 1)) ≤ 2 := by
    calc m * (Real.log m - Real.log (m - 1)) ≤ m * (1 / (m - 1)) :=
          mul_le_mul_of_nonneg_left hlog hm0.le
      _ = 1 + 1 / (m - 1) := by field_simp; ring
      _ ≤ 2 := by
          have : 1 / (m - 1) ≤ 1 := by rw [div_le_one hu0]; exact hu
          linarith
  have key : (a + 2 + Real.log (m - 1)) / (m - 1) - (a + 2 + Real.log m) / m -
      (a + Real.log m) / (m * (m - 1)) =
      (2 + m * Real.log (m - 1) - m * Real.log m) / (m * (m - 1)) := by
    field_simp; ring
  have : 0 ≤ (2 + m * Real.log (m - 1) - m * Real.log m) / (m * (m - 1)) := by
    apply div_nonneg _ (by positivity)
    nlinarith
  linarith

private lemma tele (a : ℝ) (M N : ℕ) (hM : 2 ≤ M) (hMN : M ≤ N) :
    ∑ m ∈ Finset.Ico M N, (a + Real.log m) / ((m : ℝ) * ((m : ℝ) - 1)) ≤
      (a + 2 + Real.log ((M : ℝ) - 1)) / ((M : ℝ) - 1) -
        (a + 2 + Real.log ((N : ℝ) - 1)) / ((N : ℝ) - 1) := by
  induction N, hMN using Nat.le_induction with
  | base => simp
  | succ N hMN ih =>
    rw [Finset.sum_Ico_succ_top hMN]
    have h := tele_step a (N : ℝ) (by exact_mod_cast (le_trans hM hMN))
    push_cast
    have e : ((N : ℝ) + 1 - 1) = N := by ring
    rw [e]
    linarith

private lemma card_res (M ℓ r : ℕ) (hℓ : 0 < ℓ) :
    ((Finset.Icc 1 M).filter (fun p : ℕ => p % ℓ = r)).card ≤ M / ℓ + 1 := by
  have h := Finset.card_le_card_of_injOn (fun p : ℕ => p / ℓ)
    (s := (Finset.Icc 1 M).filter (fun p : ℕ => p % ℓ = r))
    (t := Finset.range (M / ℓ + 1)) ?_ ?_
  · simpa using h
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hp
    simp only [Finset.coe_range, Set.mem_Iio]
    have := Nat.div_le_div_right (c := ℓ) hp.1.2
    omega
  · intro p hp q hq hpq
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hp hq
    simp only at hpq
    have e1 := Nat.div_add_mod p ℓ
    have e2 := Nat.div_add_mod q ℓ
    rw [hpq, hp.2] at e1
    rw [hq.2] at e2
    omega

private lemma card_Pl (M ℓ : ℕ) (hℓ : 0 < ℓ) :
    ((Finset.Icc 1 M).filter (fun p : ℕ => p.Prime ∧ (p % ℓ = 1 ∨ p % ℓ = ℓ - 1))).card ≤
      2 * (M / ℓ + 1) := by
  have hsub : (Finset.Icc 1 M).filter (fun p : ℕ => p.Prime ∧ (p % ℓ = 1 ∨ p % ℓ = ℓ - 1)) ⊆
      (Finset.Icc 1 M).filter (fun p : ℕ => p % ℓ = 1) ∪
        (Finset.Icc 1 M).filter (fun p : ℕ => p % ℓ = ℓ - 1) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_union] at hp ⊢
    rcases hp.2.2 with h | h
    · exact Or.inl ⟨hp.1, h⟩
    · exact Or.inr ⟨hp.1, h⟩
  have h1 := card_res M ℓ 1 hℓ
  have h2 := card_res M ℓ (ℓ - 1) hℓ
  have h3 := Finset.card_union_le ((Finset.Icc 1 M).filter (fun p : ℕ => p % ℓ = 1))
    ((Finset.Icc 1 M).filter (fun p : ℕ => p % ℓ = ℓ - 1))
  have h4 := Finset.card_le_card hsub
  omega

private lemma sumIcc_eq_range (K : ℕ) :
    ∑ ℓ ∈ Finset.Icc 1 K, (1 : ℝ) / ℓ = ∑ i ∈ Finset.range K, (((i + 1 : ℕ) : ℝ))⁻¹ := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]
    simp [one_div]

private lemma harm (K : ℕ) : ∑ ℓ ∈ Finset.Icc 1 K, (1 : ℝ) / ℓ ≤ 1 + Real.log K := by
  have h := harmonic_le_one_add_log K
  have e : ((harmonic K : ℚ) : ℝ) = ∑ i ∈ Finset.range K, (((i + 1 : ℕ) : ℝ))⁻¹ := by
    unfold harmonic; push_cast; rfl
  rw [sumIcc_eq_range, ← e]
  exact h

private lemma S2_bound (M : ℕ) (L : Finset ℕ) (hL : L ⊆ Finset.Icc 1 (M + 1)) (P : ℕ → Finset ℕ)
    (hP : ∀ ℓ ∈ L, (P ℓ).card ≤ 2 * (M / ℓ + 1)) :
    ∑ ℓ ∈ L, ((P ℓ).card : ℝ) ≤ 2 * M * (1 + Real.log ((M : ℝ) + 1)) + 2 * ((M : ℝ) + 1) := by
  have h1 : ∑ ℓ ∈ L, ((P ℓ).card : ℝ) ≤ ∑ ℓ ∈ L, 2 * ((M : ℝ) * (1 / ℓ) + 1) := by
    apply Finset.sum_le_sum
    intro ℓ hℓ
    have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.1 (hL hℓ)).1
    have h2 := hP ℓ hℓ
    have h3 : (((M / ℓ : ℕ)) : ℝ) ≤ (M : ℝ) / ℓ := Nat.cast_div_le
    have h4 : ((P ℓ).card : ℝ) ≤ 2 * (((M / ℓ : ℕ) : ℝ) + 1) := by exact_mod_cast h2
    have : (M : ℝ) / ℓ = (M : ℝ) * (1 / ℓ) := by ring
    linarith
  have h2 : ∑ ℓ ∈ L, 2 * ((M : ℝ) * (1 / ℓ) + 1) ≤
      ∑ ℓ ∈ Finset.Icc 1 (M + 1), 2 * ((M : ℝ) * (1 / ℓ) + 1) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hL
    intro ℓ _ _; positivity
  have h3 : ∑ ℓ ∈ Finset.Icc 1 (M + 1), 2 * ((M : ℝ) * (1 / ℓ) + 1) =
      2 * M * ∑ ℓ ∈ Finset.Icc 1 (M + 1), (1 : ℝ) / ℓ + 2 * ((M : ℝ) + 1) := by
    have e : ∀ ℓ : ℕ, 2 * ((M : ℝ) * (1 / ℓ) + 1) = (2 * M) * (1 / ℓ) + 2 := fun ℓ => by ring
    simp_rw [e]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc]
    simp only [Nat.add_sub_cancel, nsmul_eq_mul]
    push_cast
    ring
  have h4 := harm (M + 1)
  push_cast at h4
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  rw [h3] at h2
  nlinarith

private lemma f_nonneg (a : ℝ) (ha : 0 ≤ a) (m : ℕ) (hm : 2 ≤ m) :
    0 ≤ (a + Real.log m) / ((m : ℝ) * ((m : ℝ) - 1)) := by
  have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
  apply div_nonneg (by linarith)
  have : 0 ≤ (m : ℝ) - 1 := by linarith
  positivity

open Classical in
private lemma S1_bound (T B : ℝ) (hT : 3 ≤ T) (hB : 5 ≤ B) :
    ∑ ℓ ∈ (Finset.Icc 1 (⌊T⌋₊ + 1)).filter (fun ℓ : ℕ => ℓ.Prime ∧ B ≤ ℓ),
        (1 / (ℓ : ℝ)) * ∑ p ∈ (Finset.Icc 1 ⌊T⌋₊).filter
          (fun p : ℕ => p.Prime ∧ (p % ℓ = 1 ∨ p % ℓ = ℓ - 1)), 1 / (p : ℝ) ≤
      24 * (4 + Real.log (Real.log T) + Real.log B) / B := by
  have hlogT : 1 ≤ Real.log T := by
    have h3 : Real.log 3 ≤ Real.log T := Real.log_le_log (by norm_num) hT
    have : (1 : ℝ) < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have := Real.exp_one_lt_d9; linarith
    linarith
  have hlll : 0 ≤ Real.log (Real.log T) := Real.log_nonneg hlogT
  set a : ℝ := 2 + Real.log (Real.log T) with ha
  have ha0 : 0 ≤ a := by rw [ha]; linarith
  set M0 : ℕ := ⌈B⌉₊ with hM0
  have hB0 : 0 < B := by linarith
  have hM0B : B ≤ (M0 : ℝ) := Nat.le_ceil B
  have hM0B' : (M0 : ℝ) < B + 1 := Nat.ceil_lt_add_one hB0.le
  have hM05 : 5 ≤ M0 := by
    have : (5 : ℝ) ≤ M0 := le_trans hB hM0B
    exact_mod_cast this
  set M := ⌊T⌋₊ with hM
  set Lx := (Finset.Icc 1 (M + 1)).filter (fun ℓ : ℕ => ℓ.Prime ∧ B ≤ ℓ) with hLx
  have hpt : ∀ ℓ ∈ Lx, (1 / (ℓ : ℝ)) * ∑ p ∈ (Finset.Icc 1 M).filter
      (fun p : ℕ => p.Prime ∧ (p % ℓ = 1 ∨ p % ℓ = ℓ - 1)), 1 / (p : ℝ) ≤
      12 * ((a + Real.log ℓ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1))) := by
    intro ℓ hℓ
    simp only [hLx, Finset.mem_filter, Finset.mem_Icc] at hℓ
    obtain ⟨⟨hℓ1, hℓM⟩, hℓp, hBℓ⟩ := hℓ
    have h5 : 5 ≤ ℓ := by
      have : (5 : ℝ) ≤ ℓ := le_trans hB hBℓ
      exact_mod_cast this
    have h := L2MinusVanishing.lemma_4_6_bt_sum ℓ hℓp h5 T hT
    have hℓ5 : (5 : ℝ) ≤ ℓ := by exact_mod_cast h5
    have hℓ0 : (0 : ℝ) < ℓ := by linarith
    have hℓ1' : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith
    calc (1 / (ℓ : ℝ)) * _ ≤ (1 / (ℓ : ℝ)) * (12 * (2 + Real.log ℓ + Real.log (Real.log T)) / ((ℓ : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = 12 * ((a + Real.log ℓ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1))) := by
          rw [ha]; field_simp; ring
  have hsum1 : ∑ ℓ ∈ Lx, (1 / (ℓ : ℝ)) * ∑ p ∈ (Finset.Icc 1 M).filter
      (fun p : ℕ => p.Prime ∧ (p % ℓ = 1 ∨ p % ℓ = ℓ - 1)), 1 / (p : ℝ) ≤
      ∑ ℓ ∈ Lx, 12 * ((a + Real.log ℓ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1))) :=
    Finset.sum_le_sum hpt
  set N := max (M + 2) M0 with hN
  have hLsub : Lx ⊆ Finset.Ico M0 N := by
    intro ℓ hℓ
    simp only [hLx, Finset.mem_filter, Finset.mem_Icc] at hℓ
    obtain ⟨⟨hℓ1, hℓM⟩, hℓp, hBℓ⟩ := hℓ
    simp only [Finset.mem_Ico]
    refine ⟨?_, by omega⟩
    have : (M0 : ℝ) ≤ ℓ := by
      have : ⌈B⌉₊ ≤ ℓ := Nat.ceil_le.2 hBℓ
      exact_mod_cast this
    exact_mod_cast this
  have hsum2 : ∑ ℓ ∈ Lx, 12 * ((a + Real.log ℓ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1))) ≤
      12 * ∑ ℓ ∈ Finset.Ico M0 N, (a + Real.log ℓ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1)) := by
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Finset.sum_le_sum_of_subset_of_nonneg hLsub
    intro ℓ hℓ _
    exact f_nonneg a ha0 ℓ (by have := (Finset.mem_Ico.1 hℓ).1; omega)
  have hN0 : M0 ≤ N := le_max_right _ _
  have htele := tele a M0 N (by omega) hN0
  have hGN : 0 ≤ (a + 2 + Real.log ((N : ℝ) - 1)) / ((N : ℝ) - 1) := by
    have h5 : (5 : ℝ) ≤ N := by exact_mod_cast (le_trans hM05 hN0)
    have : 0 ≤ Real.log ((N : ℝ) - 1) := Real.log_nonneg (by linarith)
    apply div_nonneg (by linarith) (by linarith)
  have hM0m : B / 2 ≤ (M0 : ℝ) - 1 := by linarith
  have hM0m1 : (1 : ℝ) ≤ (M0 : ℝ) - 1 := by
    have : (5 : ℝ) ≤ M0 := by exact_mod_cast hM05
    linarith
  have hlogM0 : Real.log ((M0 : ℝ) - 1) ≤ Real.log B :=
    Real.log_le_log (by linarith) (by linarith)
  have hlogM0' : 0 ≤ Real.log ((M0 : ℝ) - 1) := Real.log_nonneg hM0m1
  have hG : (a + 2 + Real.log ((M0 : ℝ) - 1)) / ((M0 : ℝ) - 1) ≤ 2 * (a + 2 + Real.log B) / B := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have h1 : (a + 2 + Real.log ((M0 : ℝ) - 1)) * B ≤ (a + 2 + Real.log B) * B :=
      mul_le_mul_of_nonneg_right (by linarith) hB0.le
    have h2 : (a + 2 + Real.log B) * B ≤ (a + 2 + Real.log B) * (2 * ((M0 : ℝ) - 1)) := by
      apply mul_le_mul_of_nonneg_left _ (by
        have : 0 ≤ Real.log B := Real.log_nonneg (by linarith)
        linarith)
      linarith
    linarith
  calc _ ≤ _ := hsum1
    _ ≤ _ := hsum2
    _ ≤ 12 * (2 * (a + 2 + Real.log B) / B) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith
    _ = 24 * (4 + Real.log (Real.log T) + Real.log B) / B := by rw [ha]; ring

private lemma T_ge (x : ℝ) (hx : 27 ≤ x) : 3 ≤ Tpar x := by
  unfold Tpar
  calc (3 : ℝ) = (27 : ℝ) ^ (1 / 3 : ℝ) := by
        rw [show (27 : ℝ) = 3 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    _ ≤ x ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by norm_num) hx (by norm_num)

private lemma loglogT_le (x : ℝ) (hx : 27 ≤ x) : Real.log (Real.log (Tpar x)) ≤ Real.log (Real.log x) := by
  have hx0 : 0 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  unfold Tpar
  rw [Real.log_rpow hx0]
  apply Real.log_le_log (by positivity)
  linarith

open Classical in
private lemma struct_bound (x : ℝ) (hx : 27 ≤ x) (hl4 : 4 ≤ lam x) :
    x * (∑ ℓ ∈ (Finset.Icc 1 (⌊Tpar x⌋₊ + 1)).filter (fun ℓ : ℕ => ℓ.Prime ∧ Bpar x ≤ ℓ),
        (1 / (ℓ : ℝ)) * ∑ p ∈ (Finset.Icc 1 ⌊Tpar x⌋₊).filter
          (fun p : ℕ => p.Prime ∧ (p % ℓ = 1 ∨ p % ℓ = ℓ - 1)), 1 / (p : ℝ)) +
    ∑ ℓ ∈ (Finset.Icc 1 (⌊Tpar x⌋₊ + 1)).filter (fun ℓ : ℕ => ℓ.Prime ∧ Bpar x ≤ ℓ),
        (((Finset.Icc 1 ⌊Tpar x⌋₊).filter
          (fun p : ℕ => p.Prime ∧ (p % ℓ = 1 ∨ p % ℓ = ℓ - 1))).card : ℝ) ≤
    x * (24 * (4 + Real.log (Real.log x) + lam x) / Real.exp (lam x)) +
      (2 * (⌊Tpar x⌋₊ : ℝ) * (1 + Real.log ((⌊Tpar x⌋₊ : ℝ) + 1)) + 2 * ((⌊Tpar x⌋₊ : ℝ) + 1)) := by
  have hx0 : 0 < x := by linarith
  have hT3 := T_ge x hx
  have hB5 : 5 ≤ Bpar x := by
    unfold Bpar
    have := Real.add_one_le_exp (lam x); linarith
  have h1 := S1_bound (Tpar x) (Bpar x) hT3 hB5
  have hlogB : Real.log (Bpar x) = lam x := by unfold Bpar; exact Real.log_exp _
  rw [hlogB] at h1
  have h2 := loglogT_le x hx
  have hBe : Bpar x = Real.exp (lam x) := rfl
  have h3 : x * (∑ ℓ ∈ (Finset.Icc 1 (⌊Tpar x⌋₊ + 1)).filter (fun ℓ : ℕ => ℓ.Prime ∧ Bpar x ≤ ℓ),
        (1 / (ℓ : ℝ)) * ∑ p ∈ (Finset.Icc 1 ⌊Tpar x⌋₊).filter
          (fun p : ℕ => p.Prime ∧ (p % ℓ = 1 ∨ p % ℓ = ℓ - 1)), 1 / (p : ℝ)) ≤
      x * (24 * (4 + Real.log (Real.log x) + lam x) / Real.exp (lam x)) := by
    apply mul_le_mul_of_nonneg_left _ hx0.le
    refine le_trans h1 ?_
    rw [← hBe]
    apply div_le_div_of_nonneg_right _ (by linarith)
    linarith
  have h4 := S2_bound ⌊Tpar x⌋₊
    ((Finset.Icc 1 (⌊Tpar x⌋₊ + 1)).filter (fun ℓ : ℕ => ℓ.Prime ∧ Bpar x ≤ ℓ))
    (fun ℓ hℓ => (Finset.mem_filter.1 hℓ).1 |> fun h => h)
    (fun ℓ => (Finset.Icc 1 ⌊Tpar x⌋₊).filter (fun p : ℕ => p.Prime ∧ (p % ℓ = 1 ∨ p % ℓ = ℓ - 1)))
    (fun ℓ hℓ => card_Pl _ ℓ (by
      have := (Finset.mem_filter.1 hℓ).2.1.pos; exact this))
  linarith

private lemma lam_cube (x : ℝ) (h : 0 ≤ Real.log (Real.log x)) : lam x ^ 3 = Real.log (Real.log x) := by
  unfold lam
  rw [← Real.rpow_natCast, ← Real.rpow_mul h]; norm_num

private lemma lam_ge (x Λ : ℝ) (hΛ : 0 ≤ Λ) (hx : Real.exp (Real.exp (Λ ^ 3)) ≤ x) : Λ ≤ lam x := by
  have h1 : Real.exp (Λ ^ 3) ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hx
    rwa [Real.log_exp] at this
  have h2 : Λ ^ 3 ≤ Real.log (Real.log x) := by
    have := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at this
  unfold lam
  calc Λ = (Λ ^ 3) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hΛ]; norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) h2 (by norm_num)

private lemma fact_a (b : ℝ) (hb : 0 < b) : ∃ Λ : ℝ, ∀ l : ℝ, Λ ≤ l → 288 * l ^ 3 ≤ Real.exp (b * l) := by
  have h := tendsto_exp_mul_div_rpow_atTop 3 b hb
  obtain ⟨Λ, hΛ⟩ := eventually_atTop.1 (h.eventually (eventually_ge_atTop (288 : ℝ)))
  refine ⟨max Λ 1, fun l hl => ?_⟩
  have hl1 : 1 ≤ l := le_trans (le_max_right _ _) hl
  have := hΛ l (le_trans (le_max_left _ _) hl)
  have hl3 : l ^ (3 : ℝ) = l ^ 3 := by rw [← Real.rpow_natCast]; norm_num
  rw [hl3, le_div_iff₀ (by positivity)] at this
  linarith

private lemma fact_b : ∀ᶠ x : ℝ in atTop, 8 * (Real.log x) ^ 2 ≤ (Tpar x) ^ 2 := by
  have h := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (show (0 : ℝ) < 2 / 3 by norm_num)).bound
    (show (0 : ℝ) < 1 / 8 by norm_num)
  filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with x hx hx1
  have hx0 : 0 < x := by linarith
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx1.le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hl _),
    abs_of_nonneg (Real.rpow_nonneg hx0.le _)] at hx
  have e1 : Real.log x ^ (2 : ℝ) = (Real.log x) ^ 2 := by
    rw [← Real.rpow_natCast]; norm_num
  have e2 : (Tpar x) ^ 2 = x ^ (2 / 3 : ℝ) := by
    unfold Tpar
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  rw [e1] at hx
  rw [e2]
  linarith

private lemma Tcube (x : ℝ) (hx : 0 < x) : (Tpar x) ^ 3 = x := by
  unfold Tpar
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num

open Classical in
private theorem main (c : ℝ) (h0 : 0 ≤ c) (h1 : c < 1) : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    x * (∑ ℓ ∈ (Finset.Icc 1 (⌊Tpar x⌋₊ + 1)).filter (fun ℓ : ℕ => ℓ.Prime ∧ Bpar x ≤ ℓ),
        (1 / (ℓ : ℝ)) * ∑ p ∈ (Finset.Icc 1 ⌊Tpar x⌋₊).filter
          (fun p : ℕ => p.Prime ∧ (p % ℓ = 1 ∨ p % ℓ = ℓ - 1)), 1 / (p : ℝ)) +
    ∑ ℓ ∈ (Finset.Icc 1 (⌊Tpar x⌋₊ + 1)).filter (fun ℓ : ℕ => ℓ.Prime ∧ Bpar x ≤ ℓ),
        (((Finset.Icc 1 ⌊Tpar x⌋₊).filter
          (fun p : ℕ => p.Prime ∧ (p % ℓ = 1 ∨ p % ℓ = ℓ - 1))).card : ℝ) ≤
      x * Real.exp (-c * lam x) := by
  obtain ⟨Λa, hΛa⟩ := fact_a (1 - c) (by linarith)
  obtain ⟨xb, hxb⟩ := eventually_atTop.1 fact_b
  set Λ : ℝ := max Λa 4 with hΛ
  have hΛ4 : 4 ≤ Λ := le_max_right _ _
  have hΛa' : Λa ≤ Λ := le_max_left _ _
  refine ⟨max (Real.exp (Real.exp (Λ ^ 3))) xb, fun x hx => ?_⟩
  have hxe : Real.exp (Real.exp (Λ ^ 3)) ≤ x := le_trans (le_max_left _ _) hx
  have hxb' : xb ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hxe
  have hlogΛ : Real.exp (Λ ^ 3) ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hxe
    rwa [Real.log_exp] at this
  have hlog1 : 0 < Real.log x := lt_of_lt_of_le (Real.exp_pos _) hlogΛ
  have hlll : 0 ≤ Real.log (Real.log x) := by
    have h2 : Λ ^ 3 ≤ Real.log (Real.log x) := by
      have := Real.log_le_log (Real.exp_pos _) hlogΛ
      rwa [Real.log_exp] at this
    have : 0 ≤ Λ ^ 3 := by positivity
    linarith
  have hlΛ : Λ ≤ lam x := lam_ge x Λ (by linarith) hxe
  set l := lam x with hl
  have hl4 : 4 ≤ l := le_trans hΛ4 hlΛ
  have hl1 : 1 ≤ l := by linarith
  have hcube : l ^ 3 = Real.log (Real.log x) := lam_cube x hlll
  have hlogx : Real.log x = Real.exp (l ^ 3) := by rw [hcube, Real.exp_log hlog1]
  have hl3 : l ≤ l ^ 3 := by nlinarith [sq_nonneg l]
  have hlog3 : l ^ 3 + 1 ≤ Real.log x := by
    rw [hlogx]; exact Real.add_one_le_exp _
  have hx27 : 27 ≤ x := by
    have h1' : Real.exp (Λ ^ 3) ≥ Λ ^ 3 + 1 := Real.add_one_le_exp _
    have h2' : Real.exp (Real.exp (Λ ^ 3)) ≥ Real.exp (Λ ^ 3) + 1 := Real.add_one_le_exp _
    have : 4 ^ 3 ≤ Λ ^ 3 := pow_le_pow_left₀ (by norm_num) hΛ4 3
    linarith
  have hS := struct_bound x hx27 hl4
  rw [← hcube] at hS
  set T := Tpar x with hT
  have hT3 : 3 ≤ T := T_ge x hx27
  have hTx : T ^ 3 = x := Tcube x hxpos
  set E := Real.exp (-c * l) with hE
  have hEpos : 0 < E := Real.exp_pos _
  -- (i)
  have hi : x * (24 * (4 + l ^ 3 + l) / Real.exp l) ≤ x * E / 2 := by
    have h2 := hΛa l (le_trans hΛa' hlΛ)
    have h3 : Real.exp (-c * l) * Real.exp l = Real.exp ((1 - c) * l) := by
      rw [← Real.exp_add]; ring_nf
    have h4 : 24 * (4 + l ^ 3 + l) / Real.exp l ≤ E / 2 := by
      rw [div_le_iff₀ (Real.exp_pos _)]
      have : 288 * l ^ 3 ≥ 48 * (4 + l ^ 3 + l) := by nlinarith [sq_nonneg l]
      have h5 : E * Real.exp l = Real.exp ((1 - c) * l) := h3
      nlinarith
    calc x * (24 * (4 + l ^ 3 + l) / Real.exp l) ≤ x * (E / 2) :=
          mul_le_mul_of_nonneg_left h4 hxpos.le
      _ = x * E / 2 := by ring
  -- (ii)
  have hM : (⌊T⌋₊ : ℝ) ≤ T := Nat.floor_le (by linarith)
  have hM0 : (0 : ℝ) ≤ ⌊T⌋₊ := Nat.cast_nonneg _
  have hMx : (⌊T⌋₊ : ℝ) + 1 ≤ x := by
    have : T + 1 ≤ T ^ 3 := by nlinarith [sq_nonneg T]
    linarith
  have hlogM : Real.log ((⌊T⌋₊ : ℝ) + 1) ≤ Real.log x :=
    Real.log_le_log (by positivity) hMx
  have hR : 2 * (⌊T⌋₊ : ℝ) * (1 + Real.log ((⌊T⌋₊ : ℝ) + 1)) + 2 * ((⌊T⌋₊ : ℝ) + 1) ≤
      4 * T * Real.log x := by
    have h1' : 2 * (⌊T⌋₊ : ℝ) * (1 + Real.log ((⌊T⌋₊ : ℝ) + 1)) ≤ 2 * T * (1 + Real.log x) := by
      have : 0 ≤ 1 + Real.log ((⌊T⌋₊ : ℝ) + 1) := by
        have := Real.log_nonneg (show (1 : ℝ) ≤ (⌊T⌋₊ : ℝ) + 1 by linarith)
        linarith
      calc 2 * (⌊T⌋₊ : ℝ) * (1 + Real.log ((⌊T⌋₊ : ℝ) + 1)) ≤
            2 * T * (1 + Real.log ((⌊T⌋₊ : ℝ) + 1)) := by
              apply mul_le_mul_of_nonneg_right _ this; linarith
        _ ≤ 2 * T * (1 + Real.log x) := by
              apply mul_le_mul_of_nonneg_left _ (by linarith); linarith
    nlinarith
  have hEL : 1 ≤ E * Real.log x := by
    have : Real.exp (-c * l) * Real.exp (l ^ 3) = Real.exp (-c * l + l ^ 3) := by rw [← Real.exp_add]
    rw [hlogx, hE, this]
    apply Real.one_le_exp
    nlinarith
  have hfb := hxb x hxb'
  have h8 : 8 * T * (Real.log x) ^ 2 ≤ x := by
    calc 8 * T * (Real.log x) ^ 2 = T * (8 * (Real.log x) ^ 2) := by ring
      _ ≤ T * T ^ 2 := mul_le_mul_of_nonneg_left hfb (by linarith)
      _ = x := by rw [← hTx]; ring
  have hii : 4 * T * Real.log x ≤ x * E / 2 := by
    have hTL : 0 ≤ 4 * T * Real.log x := by positivity
    calc 4 * T * Real.log x = 4 * T * Real.log x * 1 := by ring
      _ ≤ 4 * T * Real.log x * (E * Real.log x) := mul_le_mul_of_nonneg_left hEL hTL
      _ = (4 * T * (Real.log x) ^ 2) * E := by ring
      _ ≤ (x / 2) * E := mul_le_mul_of_nonneg_right (by linarith [h8]) hEpos.le
      _ = x * E / 2 := by ring
  linarith

end P245FSums

open P245FSums in
open Classical in
theorem _root_.P2MRelease.sol_L2MinusVanishing_p245f_n2_sums (c : ℝ) (h0 : 0 ≤ c) (h1 : c < 1) : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    x * (∑ ℓ ∈ (Finset.Icc 1 (⌊Tpar x⌋₊ + 1)).filter (fun ℓ : ℕ => ℓ.Prime ∧ Bpar x ≤ ℓ),
        (1 / (ℓ : ℝ)) * ∑ p ∈ (Finset.Icc 1 ⌊Tpar x⌋₊).filter
          (fun p : ℕ => p.Prime ∧ (p % ℓ = 1 ∨ p % ℓ = ℓ - 1)), 1 / (p : ℝ)) +
    ∑ ℓ ∈ (Finset.Icc 1 (⌊Tpar x⌋₊ + 1)).filter (fun ℓ : ℕ => ℓ.Prime ∧ Bpar x ≤ ℓ),
        (((Finset.Icc 1 ⌊Tpar x⌋₊).filter
          (fun p : ℕ => p.Prime ∧ (p % ℓ = 1 ∨ p % ℓ = ℓ - 1))).card : ℝ) ≤
      x * Real.exp (-c * lam x) :=
  main c h0 h1
