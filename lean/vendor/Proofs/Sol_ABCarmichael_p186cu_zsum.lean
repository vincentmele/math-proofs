/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichael.p186cu_zsum`, Prove2Me theorem 9d6628aa-546b-5ac1-8fed-650722ba9ebf
  https://prove2.me/theorems/9d6628aa-546b-5ac1-8fed-650722ba9ebf
Submission 7243c05c-76fb-404b-bb36-73f5dc568859 by vincentmele,
  submitted 2026-12-23 07:54 UTC, accepted 2026-12-23 07:56 UTC.
Statement by vincentmele, published 2026-12-23 07:50 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 07:56 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichael_p186cu_zsum`;
  8 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Theorems.Thm_ABCarmichael_h_weight_lemma
open Real Filter
open scoped Topology

namespace ABCarmichael


private lemma p186cu_H (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (ha : a ≠ 0) (hca : IsCoprime (c : ℤ) a)
    (k₁ : ℕ) (hk₁ : 1 ≤ k₁) (r : ℤ) (hr : IsCoprime r (k₁ : ℤ)) :
    ∃ κ C Cd C₁ C₂ : ℝ, 0 < κ ∧ 0 ≤ C ∧ 0 ≤ Cd ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      (∀ M : ℝ, 1 ≤ M →
        |(∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, hWeight c a k₁ r m) - κ * Real.log 2| ≤
          2 * C * M ^ (-(1 : ℝ) / 3)) ∧
      (∀ t₁ t₂ : ℝ, 3 ≤ t₁ → t₁ ≤ t₂ → ∀ B : Finset ℕ, (∀ n ∈ B, t₁ ≤ n ∧ (n : ℝ) < t₂) →
        ∑ n ∈ B, hWeight c a k₁ r n ≤ κ * Real.log (t₂ / t₁) + C₂ * (t₁ - 2) ^ (-(1 : ℝ) / 3)) ∧
      (∀ t₁ t₂ : ℝ, 0 < t₁ → t₂ ≤ 5 / 2 * t₁ → ∀ B : Finset ℕ, (∀ n ∈ B, t₁ ≤ n ∧ (n : ℝ) < t₂) →
        ∑ n ∈ B, hWeight c a k₁ r n ≤ Cd) ∧
      (∀ K : ℕ, 1 ≤ K → ∑ n ∈ Finset.Icc 1 K, hWeight c a k₁ r n ≤ C₁ * (1 + Real.log K)) ∧
      (∀ d : ℕ, 1 ≤ d → ∀ ℓ : ℕ, ℓ.Prime → ¬ ℓ ∣ ((c : ℤ) * a).natAbs * k₁ →
        hWeight c a k₁ r (ℓ * d) ≤ hWeight c a k₁ r d / ((ℓ : ℝ) - 1)) := by
  obtain ⟨κ, γ, C, hκ, -, hb, hc', hd, -⟩ := h_weight_lemma c hc a ha hca k₁ hk₁ r hr
  have hnn : ∀ m, 0 ≤ hWeight c a k₁ r m := by
    intro m; unfold hWeight; split_ifs
    · positivity
    · exact le_rfl
  have hCnn : 0 ≤ C := by
    have h1 := hb 1 le_rfl
    have h0 := abs_nonneg (∑ d ∈ Finset.Icc 1 ⌊(1 : ℝ)⌋₊, hWeight c a k₁ r d - (κ * Real.log 1 + γ))
    simpa using le_trans h0 h1
  -- H at naturals
  have hHnat : ∀ K : ℕ, 1 ≤ K →
      |(∑ d ∈ Finset.Icc 1 K, hWeight c a k₁ r d) - (κ * Real.log K + γ)| ≤ C * (K : ℝ) ^ (-(1 : ℝ) / 3) := by
    intro K hK
    have := hb (K : ℝ) (by exact_mod_cast hK)
    simpa using this
  refine ⟨κ, C, |C|, κ + |γ| + C, 2 * κ + 2 * C, hκ, hCnn, abs_nonneg _, by positivity, by positivity, ?_, ?_, ?_, ?_, hc'⟩
  · intro M hM1
    have hM0 : 0 < M := by linarith
    have h1 := hb M hM1
    have h2 := hb (2 * M) (by linarith)
    have hsplit : ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, hWeight c a k₁ r m =
        (∑ d ∈ Finset.Icc 1 ⌊2 * M⌋₊, hWeight c a k₁ r d) - ∑ d ∈ Finset.Icc 1 ⌊M⌋₊, hWeight c a k₁ r d := by
      have hle : ⌊M⌋₊ ≤ ⌊2 * M⌋₊ := Nat.floor_le_floor (by linarith)
      have e : ∀ n : ℕ, Finset.Icc 1 n = Finset.Ioc 0 n := by
        intro n; ext y; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
      rw [e, e]
      have := Finset.sum_Ioc_consecutive (fun d => hWeight c a k₁ r d) (Nat.zero_le ⌊M⌋₊) hle
      linarith
    rw [hsplit]
    have hlog : Real.log (2 * M) = Real.log 2 + Real.log M := Real.log_mul (by norm_num) hM0.ne'
    have hpow : (2 * M) ^ (-(1 : ℝ) / 3) ≤ M ^ (-(1 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_nonpos hM0 (by linarith) (by norm_num)
    have hC2 : C * (2 * M) ^ (-(1 : ℝ) / 3) ≤ C * M ^ (-(1 : ℝ) / 3) :=
      mul_le_mul_of_nonneg_left hpow hCnn
    rw [abs_le] at h1 h2 ⊢
    rw [hlog] at h2
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  · intro t₁ t₂ ht1 ht12 B hB
    have hsub : B ⊆ Finset.Ioc ⌊t₁ - 1⌋₊ ⌊t₂⌋₊ := by
      intro n hn
      obtain ⟨h1, h2⟩ := hB n hn
      rw [Finset.mem_Ioc]
      constructor
      · have : t₁ - 1 < n := by linarith
        exact (Nat.floor_lt (by linarith)).mpr this
      · exact Nat.le_floor h2.le
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => hnn m)) ?_
    set u := t₁ - 1 with hu
    have hu2 : 2 ≤ u := by rw [hu]; linarith
    have hfu : (u - 1) ≤ (⌊u⌋₊ : ℝ) := by have := Nat.lt_floor_add_one u; linarith
    have hfu1 : 1 ≤ ⌊u⌋₊ := by
      have : (1 : ℝ) ≤ u := by linarith
      exact Nat.le_floor (by simpa using this)
    have hfuR : (1 : ℝ) ≤ (⌊u⌋₊ : ℝ) := by exact_mod_cast hfu1
    have hfv : ⌊u⌋₊ ≤ ⌊t₂⌋₊ := Nat.floor_le_floor (by linarith)
    have hfvR : (⌊t₂⌋₊ : ℝ) ≤ t₂ := Nat.floor_le (by linarith)
    have hsplit : ∑ m ∈ Finset.Ioc ⌊u⌋₊ ⌊t₂⌋₊, hWeight c a k₁ r m =
        (∑ d ∈ Finset.Icc 1 ⌊t₂⌋₊, hWeight c a k₁ r d) - ∑ d ∈ Finset.Icc 1 ⌊u⌋₊, hWeight c a k₁ r d := by
      have e : ∀ n : ℕ, Finset.Icc 1 n = Finset.Ioc 0 n := by
        intro n; ext y; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
      rw [e, e]
      have := Finset.sum_Ioc_consecutive (fun d => hWeight c a k₁ r d) (Nat.zero_le ⌊u⌋₊) hfv
      linarith
    rw [hsplit]
    have hA := hHnat ⌊t₂⌋₊ (le_trans hfu1 hfv)
    have hB' := hHnat ⌊u⌋₊ hfu1
    rw [abs_le] at hA hB'
    have hu1 : 1 ≤ u - 1 := by rw [hu]; linarith
    have hu10 : 0 < u - 1 := by linarith
    have hfvR1 : (1 : ℝ) ≤ (⌊t₂⌋₊ : ℝ) := le_trans hfuR (by exact_mod_cast hfv)
    -- log bounds
    have hl1 : Real.log (⌊t₂⌋₊ : ℝ) ≤ Real.log t₂ := Real.log_le_log (by linarith) hfvR
    have hl2 : Real.log (u - 1) ≤ Real.log (⌊u⌋₊ : ℝ) := Real.log_le_log hu10 hfu
    -- power bounds
    have hp1 : (⌊t₂⌋₊ : ℝ) ^ (-(1 : ℝ) / 3) ≤ (u - 1) ^ (-(1 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_nonpos hu10 (le_trans hfu (by exact_mod_cast hfv)) (by norm_num)
    have hp2 : (⌊u⌋₊ : ℝ) ^ (-(1 : ℝ) / 3) ≤ (u - 1) ^ (-(1 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_nonpos hu10 hfu (by norm_num)
    have hCp1 := mul_le_mul_of_nonneg_left hp1 hCnn
    have hCp2 := mul_le_mul_of_nonneg_left hp2 hCnn
    -- log (t₂/t₁) comparison
    have ht10 : 0 < t₁ := by linarith
    have ht20 : 0 < t₂ := by linarith
    have hu1' : u - 1 = t₁ - 2 := by rw [hu]; ring
    have hpos2 : 0 < t₁ - 2 := by linarith
    have hlogsplit' : Real.log t₂ - Real.log (t₁ - 2) = Real.log (t₂ / t₁) + Real.log (t₁ / (t₁ - 2)) := by
      rw [Real.log_div ht20.ne' ht10.ne', Real.log_div ht10.ne' hpos2.ne']; ring
    have hlog2 : Real.log (t₁ / (t₁ - 2)) ≤ 2 / (t₁ - 2) := by
      have hpos : 0 < t₁ - 2 := by linarith
      have := Real.log_le_sub_one_of_pos (div_pos ht10 hpos)
      have e : t₁ / (t₁ - 2) - 1 = 2 / (t₁ - 2) := by field_simp; ring
      linarith
    rw [hu1'] at hp1 hp2 hCp1 hCp2 hl2 hu10 hu1
    have hinv : 2 / (t₁ - 2) ≤ 2 * (t₁ - 2) ^ (-(1 : ℝ) / 3) := by
      have h3 : (t₁ - 2) ^ (-(1 : ℝ) / 3) ≥ (t₁ - 2)⁻¹ := by
        have : (t₁ - 2) ^ (-(1 : ℝ)) ≤ (t₁ - 2) ^ (-(1 : ℝ) / 3) :=
          Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
        rwa [Real.rpow_neg_one] at this
      calc 2 / (t₁ - 2) = 2 * (t₁ - 2)⁻¹ := by rw [div_eq_mul_inv]
        _ ≤ 2 * (t₁ - 2) ^ (-(1 : ℝ) / 3) := by linarith
    have hκl := mul_le_mul_of_nonneg_left (show Real.log (⌊t₂⌋₊ : ℝ) - Real.log (⌊u⌋₊ : ℝ) ≤
      Real.log (t₂ / t₁) + 2 / (t₁ - 2) by linarith) hκ.le
    have hκ2 : κ * (2 / (t₁ - 2)) ≤ κ * (2 * (t₁ - 2) ^ (-(1 : ℝ) / 3)) :=
      mul_le_mul_of_nonneg_left hinv hκ.le
    have hq1 : (0 : ℝ) ≤ (t₁ - 2) ^ (-(1 : ℝ) / 3) := Real.rpow_nonneg hu10.le _
    nlinarith [hA.2, hB'.1, hκl, hκ2, hCp1, hCp2]
  · intro t₁ t₂ ht1 ht2 B hB
    have hd' := hd (t₁ / 2) (by linarith)
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ => hnn m)) (le_trans hd' (le_abs_self C))
    intro n hn
    obtain ⟨h1, h2⟩ := hB n hn
    rw [Finset.mem_filter, Finset.mem_Icc]
    have h3 : (n : ℝ) ≤ 5 * (t₁ / 2) := by linarith
    have hn1 : 1 ≤ n := by
      have : (0 : ℝ) < n := by linarith
      exact_mod_cast this
    refine ⟨⟨hn1, Nat.le_floor h3⟩, by linarith⟩
  · intro K hK
    have h := hHnat K hK
    rw [abs_le] at h
    have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have hlK : 0 ≤ Real.log K := Real.log_nonneg hKR
    have hp : (K : ℝ) ^ (-(1 : ℝ) / 3) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hKR (by norm_num)
    have hCp := mul_le_mul_of_nonneg_left hp hCnn
    have hγ := le_abs_self γ
    nlinarith [h.2, mul_nonneg hκ.le hlK, abs_nonneg γ, mul_nonneg (abs_nonneg γ) hlK, mul_nonneg hCnn hlK]



private lemma p186cu_sum_swap (S Nf : Finset ℕ) (Q : ℕ → ℕ → Prop) [∀ n s, Decidable (Q n s)] (w : ℕ → ℝ) :
    ∑ n ∈ Nf, (((S.filter (fun s : ℕ => Q n s)).card : ℕ) : ℝ) * w n =
      ∑ s ∈ S, ∑ n ∈ Nf.filter (fun n : ℕ => Q n s), w n := by
  simp_rw [Finset.card_filter]
  push_cast
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  by_cases h : Q n s
  · simp [h]
  · simp [h]

private lemma p186cu_ell_s (c : ℕ) (a : ℤ) (k₁ : ℕ) (r : ℤ) (ℓ N' Ml Mp : ℕ) (F : ℤ)
    (hℓ : ℓ.Prime) (hnd : ¬ ℓ ∣ ((c : ℤ) * a).natAbs * k₁)
    (hmul : ∀ d : ℕ, 1 ≤ d → ∀ ℓ : ℕ, ℓ.Prime → ¬ ℓ ∣ ((c : ℤ) * a).natAbs * k₁ →
        hWeight c a k₁ r (ℓ * d) ≤ hWeight c a k₁ r d / ((ℓ : ℝ) - 1))
    (hMl : 1 ≤ Ml) (hMp : 1 ≤ Mp)
    (Bd : ℝ) (hBd : ∀ B : Finset ℕ, (∀ n ∈ B, (F : ℝ) / (ℓ * Mp) ≤ n ∧ (n : ℝ) < (F : ℝ) / (ℓ * Ml)) →
      ∑ n ∈ B, hWeight c a k₁ r n ≤ Bd) :
    ∑ n ∈ (Finset.Icc 1 N').filter (fun n : ℕ => ℓ ∣ n ∧ (n : ℤ) * Ml < F ∧ F ≤ (n : ℤ) * Mp),
        hWeight c a k₁ r n ≤ Bd / ((ℓ : ℝ) - 1) := by
  have hnn : ∀ m, 0 ≤ hWeight c a k₁ r m := by
    intro m; unfold hWeight; split_ifs
    · positivity
    · exact le_rfl
  have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ.pos
  have hℓ1 : (0 : ℝ) < (ℓ : ℝ) - 1 := by
    have : (1 : ℝ) < ℓ := by exact_mod_cast hℓ.one_lt
    linarith
  set B := (Finset.Icc 1 N').filter (fun n' : ℕ => ((ℓ * n' : ℕ) : ℤ) * Ml < F ∧ F ≤ ((ℓ * n' : ℕ) : ℤ) * Mp) with hB
  calc ∑ n ∈ (Finset.Icc 1 N').filter (fun n : ℕ => ℓ ∣ n ∧ (n : ℤ) * Ml < F ∧ F ≤ (n : ℤ) * Mp), hWeight c a k₁ r n
      ≤ ∑ n ∈ B.image (fun n' => ℓ * n'), hWeight c a k₁ r n := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro n hn
          rw [Finset.mem_filter, Finset.mem_Icc] at hn
          obtain ⟨⟨h1, h2⟩, ⟨k, rfl⟩, h3, h4⟩ := hn
          rw [Finset.mem_image]
          refine ⟨k, ?_, rfl⟩
          rw [hB, Finset.mem_filter, Finset.mem_Icc]
          have hk : 1 ≤ k := by
            rcases Nat.eq_zero_or_pos k with h | h
            · rw [h] at h1; simp at h1
            · exact h
          exact ⟨⟨hk, le_trans (Nat.le_mul_of_pos_left k hℓ.pos) h2⟩, h3, h4⟩
        · intro m _ _; exact hnn m
    _ = ∑ n' ∈ B, hWeight c a k₁ r (ℓ * n') := by
        apply Finset.sum_image
        intro m1 _ m2 _ he
        exact Nat.eq_of_mul_eq_mul_left hℓ.pos he
    _ ≤ ∑ n' ∈ B, hWeight c a k₁ r n' / ((ℓ : ℝ) - 1) := by
        apply Finset.sum_le_sum
        intro n' hn'
        rw [hB, Finset.mem_filter, Finset.mem_Icc] at hn'
        exact hmul n' hn'.1.1 ℓ hℓ hnd
    _ = (∑ n' ∈ B, hWeight c a k₁ r n') / ((ℓ : ℝ) - 1) := by rw [Finset.sum_div]
    _ ≤ Bd / ((ℓ : ℝ) - 1) := by
        apply div_le_div_of_nonneg_right _ hℓ1.le
        apply hBd
        intro n' hn'
        rw [hB, Finset.mem_filter] at hn'
        obtain ⟨_, h3, h4⟩ := hn'
        have hMl' : (0 : ℝ) < Ml := by exact_mod_cast hMl
        have hMp' : (0 : ℝ) < Mp := by exact_mod_cast hMp
        constructor
        · rw [div_le_iff₀ (by positivity)]
          have : (F : ℝ) ≤ ((ℓ * n' : ℕ) : ℝ) * Mp := by exact_mod_cast h4
          push_cast at this
          nlinarith
        · rw [lt_div_iff₀ (by positivity)]
          have : ((ℓ * n' : ℕ) : ℝ) * Ml < F := by exact_mod_cast h3
          push_cast at this
          nlinarith

private lemma p186cu_ell_all (c : ℕ) (a : ℤ) (k₁ : ℕ) (r : ℤ) (ℓ N' : ℕ)
    (hℓ : ℓ.Prime) (hnd : ¬ ℓ ∣ ((c : ℤ) * a).natAbs * k₁)
    (hmul : ∀ d : ℕ, 1 ≤ d → ∀ ℓ : ℕ, ℓ.Prime → ¬ ℓ ∣ ((c : ℤ) * a).natAbs * k₁ →
        hWeight c a k₁ r (ℓ * d) ≤ hWeight c a k₁ r d / ((ℓ : ℝ) - 1)) :
    ∑ n ∈ (Finset.Icc 1 N').filter (fun n : ℕ => ℓ ∣ n), hWeight c a k₁ r n ≤
      (∑ n ∈ Finset.Icc 1 N', hWeight c a k₁ r n) / ((ℓ : ℝ) - 1) := by
  have hnn : ∀ m, 0 ≤ hWeight c a k₁ r m := by
    intro m; unfold hWeight; split_ifs
    · positivity
    · exact le_rfl
  calc ∑ n ∈ (Finset.Icc 1 N').filter (fun n : ℕ => ℓ ∣ n), hWeight c a k₁ r n
      ≤ ∑ n ∈ (Finset.Icc 1 N').image (fun n' => ℓ * n'), hWeight c a k₁ r n := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro n hn
          rw [Finset.mem_filter, Finset.mem_Icc] at hn
          obtain ⟨⟨h1, h2⟩, ⟨k, rfl⟩⟩ := hn
          rw [Finset.mem_image]
          refine ⟨k, ?_, rfl⟩
          rw [Finset.mem_Icc]
          have hk : 1 ≤ k := by
            rcases Nat.eq_zero_or_pos k with h | h
            · rw [h] at h1; simp at h1
            · exact h
          exact ⟨hk, le_trans (Nat.le_mul_of_pos_left k hℓ.pos) h2⟩
        · intro m _ _; exact hnn m
    _ = ∑ n' ∈ Finset.Icc 1 N', hWeight c a k₁ r (ℓ * n') := by
        apply Finset.sum_image
        intro m1 _ m2 _ he
        exact Nat.eq_of_mul_eq_mul_left hℓ.pos he
    _ ≤ ∑ n' ∈ Finset.Icc 1 N', hWeight c a k₁ r n' / ((ℓ : ℝ) - 1) := by
        apply Finset.sum_le_sum
        intro n' hn'
        rw [Finset.mem_Icc] at hn'
        exact hmul n' hn'.1 ℓ hℓ hnd
    _ = _ := by rw [Finset.sum_div]

private lemma p186cu_rho_le (y : ℝ) (hy : 2 ≤ y) :
    (⌊2 * y⌋₊ : ℝ) / (⌊y⌋₊ : ℝ) ≤ 2 + 2 / (y - 1) := by
  have h1 : (⌊2 * y⌋₊ : ℝ) ≤ 2 * y := Nat.floor_le (by linarith)
  have h2 : y - 1 ≤ (⌊y⌋₊ : ℝ) := by have := Nat.lt_floor_add_one y; linarith
  have hpos : 0 < y - 1 := by linarith
  rw [div_le_iff₀ (by linarith)]
  have e : (2 + 2 / (y - 1)) * (y - 1) = 2 * y := by field_simp; ring
  calc (⌊2 * y⌋₊ : ℝ) ≤ 2 * y := h1
    _ = (2 + 2 / (y - 1)) * (y - 1) := e.symm
    _ ≤ (2 + 2 / (y - 1)) * (⌊y⌋₊ : ℝ) := mul_le_mul_of_nonneg_left h2 (by positivity)

private lemma p186cu_zs_bd (c : ℕ) (a : ℤ) (k₁ : ℕ) (r : ℤ) (x σ η κ C₂ Cd M₀ : ℝ) (ℓ Ml Mp : ℕ)
    (hκ : 0 < κ) (hC₂ : 0 ≤ C₂) (hxpos : 0 < x) (hxσ : 6 ≤ x ^ σ)
    (hℓpos : (0 : ℝ) < ℓ) (hMl1 : 1 ≤ Ml) (hMlp : Ml ≤ Mp)
    (hMpx : (Mp : ℝ) ≤ x ^ (1 / 2 - η : ℝ)) (hM5 : 5 ≤ M₀)
    (hρ : (Mp : ℝ) / Ml ≤ 2 + 2 / (M₀ - 1))
    (hΦ : κ * Real.log (2 + 2 / (M₀ - 1)) + C₂ * ((x ^ σ) / 2 - 2) ^ (-(1 : ℝ) / 3) < κ * Real.log 2 + σ)
    (H1 : ∀ t₁ t₂ : ℝ, 3 ≤ t₁ → t₁ ≤ t₂ → ∀ B : Finset ℕ, (∀ n ∈ B, t₁ ≤ n ∧ (n : ℝ) < t₂) →
        ∑ n ∈ B, hWeight c a k₁ r n ≤ κ * Real.log (t₂ / t₁) + C₂ * (t₁ - 2) ^ (-(1 : ℝ) / 3))
    (H2 : ∀ t₁ t₂ : ℝ, 0 < t₁ → t₂ ≤ 5 / 2 * t₁ → ∀ B : Finset ℕ, (∀ n ∈ B, t₁ ≤ n ∧ (n : ℝ) < t₂) →
        ∑ n ∈ B, hWeight c a k₁ r n ≤ Cd)
    (F : ℤ) (hF : x / 2 ≤ (F : ℝ)) (Bset : Finset ℕ)
    (hBset : ∀ n ∈ Bset, (F : ℝ) / (ℓ * Mp) ≤ n ∧ (n : ℝ) < (F : ℝ) / (ℓ * Ml)) :
    ∑ n ∈ Bset, hWeight c a k₁ r n ≤
      (if (ℓ : ℝ) ≤ x ^ (1 / 2 + η - σ) then κ * Real.log 2 + σ else Cd) := by
  have hMlpos : (0 : ℝ) < Ml := by exact_mod_cast hMl1
  have hMp1 : 1 ≤ Mp := le_trans hMl1 hMlp
  have hMppos : (0 : ℝ) < Mp := by exact_mod_cast hMp1
  have hFpos : (0 : ℝ) < F := by linarith
  set t₁ : ℝ := (F : ℝ) / (ℓ * Mp) with ht₁
  set t₂ : ℝ := (F : ℝ) / (ℓ * Ml) with ht₂
  have ht1pos : 0 < t₁ := by positivity
  have hrat : t₂ / t₁ = (Mp : ℝ) / Ml := by
    rw [ht₁, ht₂]; field_simp
  have ht12 : t₁ ≤ t₂ := by
    rw [ht₁, ht₂]
    apply div_le_div_of_nonneg_left hFpos.le (by positivity)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hMlp) hℓpos.le
  have hM4 : (4 : ℝ) ≤ M₀ - 1 := by linarith
  have hρ2 : 2 / (M₀ - 1) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  by_cases hreg : (ℓ : ℝ) ≤ x ^ (1 / 2 + η - σ)
  · rw [if_pos hreg]
    have hg : x ^ (1 / 2 + η - σ) * x ^ (1 / 2 - η : ℝ) = x ^ (1 - σ) := by
      rw [← Real.rpow_add hxpos]; congr 1; ring
    have hxx : x = x ^ (1 - σ) * x ^ σ := by
      rw [← Real.rpow_add hxpos]; simp
    have hxs : 0 < x ^ σ := Real.rpow_pos_of_pos hxpos _
    have hxs1 : 0 < x ^ (1 - σ) := Real.rpow_pos_of_pos hxpos _
    have hℓMp : (ℓ : ℝ) * Mp ≤ x ^ (1 - σ) := by
      rw [← hg]
      exact mul_le_mul hreg hMpx hMppos.le (Real.rpow_pos_of_pos hxpos _).le
    have ht1ge : x ^ σ / 2 ≤ t₁ := by
      rw [ht₁, le_div_iff₀ (by positivity)]
      have : x ^ σ / 2 * ((ℓ : ℝ) * Mp) ≤ x ^ σ / 2 * x ^ (1 - σ) :=
        mul_le_mul_of_nonneg_left hℓMp (by positivity)
      nlinarith
    have h3 : 3 ≤ t₁ := by linarith
    have hH := H1 t₁ t₂ h3 ht12 Bset hBset
    have hlog : Real.log (t₂ / t₁) ≤ Real.log (2 + 2 / (M₀ - 1)) := by
      rw [hrat]
      apply Real.log_le_log (by positivity) hρ
    have hq : 0 < x ^ σ / 2 - 2 := by linarith
    have hpw : (t₁ - 2) ^ (-(1 : ℝ) / 3) ≤ (x ^ σ / 2 - 2) ^ (-(1 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_nonpos hq (by linarith) (by norm_num)
    have h4 := mul_le_mul_of_nonneg_left hlog hκ.le
    have h5 := mul_le_mul_of_nonneg_left hpw hC₂
    linarith
  · rw [if_neg hreg]
    refine H2 t₁ t₂ ht1pos ?_ Bset hBset
    have h1 : t₂ = (Mp : ℝ) / Ml * t₁ := by
      rw [ht₁, ht₂]; field_simp
    rw [h1]
    have : (Mp : ℝ) / Ml ≤ 5 / 2 := by linarith
    exact mul_le_mul_of_nonneg_right this ht1pos.le

private lemma p186cu_zs_core (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (k₁ : ℕ) (r : ℤ) (x σ η Bv C₁ : ℝ) (ℓ Ml Mp : ℕ)
    (hx1 : 1 ≤ Real.log x) (hx2 : 2 ≤ x) (hxa : 2 * |(a : ℝ)| + 1 ≤ x)
    (hη : 0 < η) (hσ : 0 < σ) (hση : σ < 1 / 2 - η)
    (hℓ : ℓ.Prime) (hℓ1 : (0 : ℝ) < (ℓ : ℝ) - 1) (hnd : ¬ ℓ ∣ ((c : ℤ) * a).natAbs * k₁)
    (hmul : ∀ d : ℕ, 1 ≤ d → ∀ ℓ : ℕ, ℓ.Prime → ¬ ℓ ∣ ((c : ℤ) * a).natAbs * k₁ →
        hWeight c a k₁ r (ℓ * d) ≤ hWeight c a k₁ r d / ((ℓ : ℝ) - 1))
    (hMl1 : 1 ≤ Ml) (hMp1 : 1 ≤ Mp) (hBv0 : 0 ≤ Bv) (hC₁ : 0 ≤ C₁)
    (H3 : ∀ K : ℕ, 1 ≤ K → ∑ n ∈ Finset.Icc 1 K, hWeight c a k₁ r n ≤ C₁ * (1 + Real.log K))
    (hBd : ∀ F : ℤ, x / 2 ≤ (F : ℝ) → ∀ Bset : Finset ℕ,
        (∀ n ∈ Bset, (F : ℝ) / (ℓ * Mp) ≤ n ∧ (n : ℝ) < (F : ℝ) / (ℓ * Ml)) →
        ∑ n ∈ Bset, hWeight c a k₁ r n ≤ Bv) :
    ∑ n ∈ (Finset.Icc 1 ⌊x ^ (1 / 2 + η + σ)⌋₊).filter (fun n : ℕ => ℓ ∣ n),
      (((((Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun s : ℕ => (n : ℤ) * Ml < (c : ℤ) * s - a ∧
          (c : ℤ) * s - a ≤ (n : ℤ) * Mp)).card : ℕ) : ℝ) + x ^ (1 - σ)) * hWeight c a k₁ r n ≤
      1 / ((ℓ : ℝ) - 1) * ((x + 1) * Bv + x ^ (1 - σ) * (2 * C₁ * Real.log x)) := by
  have hxpos : 0 < x := by linarith
  set N' : ℕ := ⌊x ^ (1 / 2 + η + σ)⌋₊ with hN'
  set S : Finset ℕ := Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊ with hS
  set Nl : Finset ℕ := (Finset.Icc 1 N').filter (fun n : ℕ => ℓ ∣ n) with hNl
  have hZ := p186cu_sum_swap S Nl
    (fun n s => (n : ℤ) * Ml < (c : ℤ) * s - a ∧ (c : ℤ) * s - a ≤ (n : ℤ) * Mp)
    (fun n => hWeight c a k₁ r n)
  have hs : ∀ s ∈ S, ∑ n ∈ Nl.filter (fun n : ℕ => (n : ℤ) * Ml < (c : ℤ) * s - a ∧
      (c : ℤ) * s - a ≤ (n : ℤ) * Mp), hWeight c a k₁ r n ≤ Bv / ((ℓ : ℝ) - 1) := by
    intro s hs
    rw [hS, Finset.mem_Ioc] at hs
    have hsx : x < s := by
      have := Nat.lt_floor_add_one x
      have h2 : (⌊x⌋₊ : ℝ) + 1 ≤ s := by exact_mod_cast hs.1
      linarith
    have hFge : x / 2 ≤ (((c : ℤ) * s - a : ℤ) : ℝ) := by
      push_cast
      have h1 : (s : ℝ) ≤ c * s := by
        have : (1 : ℝ) ≤ c := by exact_mod_cast hc
        nlinarith
      have h2 : (a : ℝ) ≤ |(a : ℝ)| := le_abs_self _
      linarith
    rw [hNl, Finset.filter_filter]
    exact p186cu_ell_s c a k₁ r ℓ N' Ml Mp ((c : ℤ) * s - a) hℓ hnd hmul hMl1 hMp1 Bv
      (hBd _ hFge)
  have hcard : (S.card : ℝ) ≤ x + 1 := by
    rw [hS, Nat.card_Ioc]
    have h1 : ((⌊2 * x⌋₊ : ℕ) : ℝ) ≤ 2 * x := Nat.floor_le (by linarith)
    have h2 : x - 1 ≤ ((⌊x⌋₊ : ℕ) : ℝ) := by have := Nat.lt_floor_add_one x; linarith
    have h3 : ⌊x⌋₊ ≤ ⌊2 * x⌋₊ := Nat.floor_le_floor (by linarith)
    have : (((⌊2 * x⌋₊ - ⌊x⌋₊ : ℕ)) : ℝ) = (⌊2 * x⌋₊ : ℝ) - ⌊x⌋₊ := by
      rw [Nat.cast_sub h3]
    rw [this]; linarith
  have hZb : ∑ n ∈ Nl, (((S.filter (fun s : ℕ => (n : ℤ) * Ml < (c : ℤ) * s - a ∧
      (c : ℤ) * s - a ≤ (n : ℤ) * Mp)).card : ℕ) : ℝ) * hWeight c a k₁ r n ≤
      (x + 1) * (Bv / ((ℓ : ℝ) - 1)) := by
    rw [hZ]
    calc ∑ s ∈ S, ∑ n ∈ Nl.filter (fun n : ℕ => (n : ℤ) * Ml < (c : ℤ) * s - a ∧
          (c : ℤ) * s - a ≤ (n : ℤ) * Mp), hWeight c a k₁ r n
        ≤ ∑ s ∈ S, Bv / ((ℓ : ℝ) - 1) := Finset.sum_le_sum hs
      _ = (S.card : ℝ) * (Bv / ((ℓ : ℝ) - 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (x + 1) * (Bv / ((ℓ : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_right hcard (div_nonneg hBv0 hℓ1.le)
  have hN'x : (N' : ℝ) ≤ x := by
    have h1 : (N' : ℝ) ≤ x ^ (1 / 2 + η + σ) := Nat.floor_le (by positivity)
    have h2 : x ^ (1 / 2 + η + σ) ≤ x ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [Real.rpow_one] at h2
    linarith
  have hsum : ∑ n ∈ Finset.Icc 1 N', hWeight c a k₁ r n ≤ 2 * C₁ * Real.log x := by
    by_cases hN0 : N' = 0
    · rw [hN0]; simp; positivity
    · have hN1 : 1 ≤ N' := by omega
      have h1 := H3 N' hN1
      have hN1R : (1 : ℝ) ≤ N' := by exact_mod_cast hN1
      have hl : Real.log (N' : ℝ) ≤ Real.log x :=
        Real.log_le_log (by linarith) hN'x
      calc _ ≤ C₁ * (1 + Real.log N') := h1
        _ ≤ C₁ * (1 + Real.log x) := mul_le_mul_of_nonneg_left (by linarith) hC₁
        _ ≤ 2 * C₁ * Real.log x := by nlinarith
  have hζ := p186cu_ell_all c a k₁ r ℓ N' hℓ hnd hmul
  have hζ0 : 0 ≤ x ^ (1 - σ) := (Real.rpow_pos_of_pos hxpos _).le
  have hζb : x ^ (1 - σ) * ∑ n ∈ Nl, hWeight c a k₁ r n ≤
      x ^ (1 - σ) * (2 * C₁ * Real.log x / ((ℓ : ℝ) - 1)) := by
    apply mul_le_mul_of_nonneg_left _ hζ0
    refine le_trans hζ ?_
    exact div_le_div_of_nonneg_right hsum hℓ1.le
  have hsplit : ∑ n ∈ Nl, ((((S.filter (fun s : ℕ => (n : ℤ) * Ml < (c : ℤ) * s - a ∧
      (c : ℤ) * s - a ≤ (n : ℤ) * Mp)).card : ℕ) : ℝ) + x ^ (1 - σ)) * hWeight c a k₁ r n =
      ∑ n ∈ Nl, (((S.filter (fun s : ℕ => (n : ℤ) * Ml < (c : ℤ) * s - a ∧
      (c : ℤ) * s - a ≤ (n : ℤ) * Mp)).card : ℕ) : ℝ) * hWeight c a k₁ r n +
      x ^ (1 - σ) * ∑ n ∈ Nl, hWeight c a k₁ r n := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _; ring
  rw [hsplit]
  refine le_trans (add_le_add hZb hζb) (le_of_eq ?_)
  field_simp

private theorem p186cu_zsum_aux (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (ha : a ≠ 0) (hca : IsCoprime (c : ℤ) a)
    (k₁ : ℕ) (hk₁ : 1 ≤ k₁) (r : ℤ) (hr : IsCoprime r (k₁ : ℤ)) (η : ℝ) (hη : 0 < η) (hη2 : η < 1 / 2)
    (M : ℝ → ℝ) (hM : ∀ x, M x = x ^ (1 / 2 - η : ℝ) / (2 * k₁)) (β : ℝ) (hβ0 : 0 < β) :
    ∃ κ Cd C₁ : ℝ, 0 < κ ∧ 0 ≤ Cd ∧ 0 ≤ C₁ ∧
      (∀ δ : ℝ, 0 < δ → ∀ᶠ x : ℝ in atTop,
        |(∑ m ∈ Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊, hWeight c a k₁ r m) - κ * Real.log 2| ≤ δ) ∧
      ∀ σ : ℝ, 0 < σ → σ < 1 / 2 - η → ∀ᶠ x : ℝ in atTop, ∀ ℓ : ℕ, ℓ.Prime → x ^ β < ℓ →
        ∑ n ∈ (Finset.Icc 1 ⌊x ^ (1 / 2 + η + σ)⌋₊).filter (fun n : ℕ => ℓ ∣ n),
          (((((Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun s : ℕ => (n : ℤ) * ⌊M x⌋₊ < (c : ℤ) * s - a ∧
          (c : ℤ) * s - a ≤ (n : ℤ) * ⌊2 * M x⌋₊)).card : ℕ) : ℝ) + x ^ (1 - σ)) * hWeight c a k₁ r n ≤
        1 / ((ℓ : ℝ) - 1) * ((x + 1) * (if (ℓ : ℝ) ≤ x ^ (1 / 2 + η - σ) then κ * Real.log 2 + σ else Cd) +
          x ^ (1 - σ) * (C₁ * Real.log x))
 := by
  obtain ⟨κ, C, Cd, C₁, C₂, hκ, hC, hCd, hC₁, hC₂, hW, H1, H2, H3, hmul⟩ :=
    p186cu_H c hc a ha hca k₁ hk₁ r hr
  have hθ : 0 < 1 / 2 - η := by linarith
  have hk0 : (0 : ℝ) < 2 * k₁ := by
    have : (1 : ℝ) ≤ k₁ := by exact_mod_cast hk₁
    linarith
  have hMt : Tendsto M atTop atTop := by
    have : M = fun x : ℝ => x ^ (1 / 2 - η : ℝ) / (2 * k₁) := funext hM
    rw [this]
    exact (tendsto_rpow_atTop hθ).atTop_div_const hk0
  refine ⟨κ, Cd, 2 * C₁, hκ, hCd, by positivity, ?_, ?_⟩
  · intro δ hδ
    have h1 : Tendsto (fun x : ℝ => 2 * C * (M x) ^ (-(1 : ℝ) / 3)) atTop (𝓝 (2 * C * 0)) := by
      apply Tendsto.const_mul
      have := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hMt
      convert this using 2
      simp only [Function.comp]
      congr 1; ring
    rw [mul_zero] at h1
    filter_upwards [h1.eventually (ge_mem_nhds hδ), hMt.eventually_ge_atTop 1] with x hx hM1
    exact le_trans (hW (M x) hM1) hx
  · intro σ hσ hση
    -- limit of the regime-1 bound
    have hlim : Tendsto (fun x : ℝ => κ * Real.log (2 + 2 / (M x - 1)) +
        C₂ * ((x ^ σ) / 2 - 2) ^ (-(1 : ℝ) / 3)) atTop (𝓝 (κ * Real.log 2 + C₂ * 0)) := by
      apply Tendsto.add
      · apply Tendsto.const_mul
        have h1 : Tendsto (fun x : ℝ => 2 / (M x - 1)) atTop (𝓝 0) := by
          apply Tendsto.div_atTop tendsto_const_nhds
          exact tendsto_atTop_add_const_right _ (-1) hMt |>.congr (fun x => by ring)
        have h2 : Tendsto (fun x : ℝ => 2 + 2 / (M x - 1)) atTop (𝓝 (2 + 0)) :=
          tendsto_const_nhds.add h1
        rw [add_zero] at h2
        exact (Real.continuousAt_log (by norm_num)).tendsto.comp h2
      · apply Tendsto.const_mul
        have h1 : Tendsto (fun x : ℝ => (x ^ σ) / 2 - 2) atTop atTop := by
          have := ((tendsto_rpow_atTop hσ).atTop_div_const (by norm_num : (0 : ℝ) < 2))
          exact tendsto_atTop_add_const_right _ (-2) this |>.congr (fun x => by ring)
        have := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp h1
        convert this using 2
        simp only [Function.comp]
        congr 1; ring
    rw [mul_zero, add_zero] at hlim
    have hn0 : 0 < ((c : ℤ) * a).natAbs * k₁ := by
      apply Nat.mul_pos _ (by omega)
      apply Int.natAbs_pos.mpr
      have : (c : ℤ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
      exact mul_ne_zero this ha
    filter_upwards [hlim.eventually (gt_mem_nhds (by linarith : κ * Real.log 2 < κ * Real.log 2 + σ)),
      hMt.eventually_ge_atTop 5, eventually_ge_atTop (Real.exp 1),
      eventually_ge_atTop (2 * |(a : ℝ)| + 1),
      (tendsto_rpow_atTop hβ0).eventually_gt_atTop (((c : ℤ) * a).natAbs * k₁ : ℕ),
      (tendsto_rpow_atTop hσ).eventually_ge_atTop (6 : ℝ)]
      with x hΦ hM5 hxe hxa hβx hxσ
    intro ℓ hℓ hℓx
    have hx1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le (by linarith [Real.add_one_le_exp (1 : ℝ)])).mpr hxe
    have hx2 : 2 ≤ x := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hxe
    have hxpos : 0 < x := by linarith
    have hnd : ¬ ℓ ∣ ((c : ℤ) * a).natAbs * k₁ := by
      intro hd
      have := Nat.le_of_dvd hn0 hd
      have h2 : (ℓ : ℝ) ≤ (((c : ℤ) * a).natAbs * k₁ : ℕ) := by exact_mod_cast this
      linarith
    have hℓ1 : (0 : ℝ) < (ℓ : ℝ) - 1 := by
      have : (1 : ℝ) < ℓ := by exact_mod_cast hℓ.one_lt
      linarith
    have hℓpos : (0 : ℝ) < ℓ := by linarith
    have hMlR : M x - 1 ≤ ((⌊M x⌋₊ : ℕ) : ℝ) := by have := Nat.lt_floor_add_one (M x); linarith
    have hMl1 : 1 ≤ ⌊M x⌋₊ := Nat.le_floor (by norm_num; linarith)
    have hMlp : ⌊M x⌋₊ ≤ ⌊2 * M x⌋₊ := Nat.floor_le_floor (by linarith)
    have hMp1 : 1 ≤ ⌊2 * M x⌋₊ := le_trans hMl1 hMlp
    have hρ := p186cu_rho_le (M x) (by linarith)
    have hMpx : ((⌊2 * M x⌋₊ : ℕ) : ℝ) ≤ x ^ (1 / 2 - η : ℝ) := by
      have h1 : ((⌊2 * M x⌋₊ : ℕ) : ℝ) ≤ 2 * M x := Nat.floor_le (by linarith)
      have hk : (1 : ℝ) ≤ k₁ := by exact_mod_cast hk₁
      have hg : 0 < x ^ (1 / 2 - η : ℝ) := Real.rpow_pos_of_pos hxpos _
      have e : 2 * M x = x ^ (1 / 2 - η : ℝ) / k₁ := by rw [hM x]; field_simp
      refine le_trans (le_trans h1 (le_of_eq e)) ?_
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hBv0 : 0 ≤ (if (ℓ : ℝ) ≤ x ^ (1 / 2 + η - σ) then κ * Real.log 2 + σ else Cd) := by
      split_ifs
      · have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
      · exact hCd
    have hcore := p186cu_zs_core c hc a k₁ r x σ η _ C₁ ℓ ⌊M x⌋₊ ⌊2 * M x⌋₊ hx1 hx2 hxa hη hσ hση hℓ hℓ1 hnd
      hmul hMl1 hMp1 hBv0 hC₁ H3
      (fun F hF Bset hBset => p186cu_zs_bd c a k₁ r x σ η κ C₂ Cd (M x) ℓ ⌊M x⌋₊ ⌊2 * M x⌋₊ hκ hC₂ hxpos hxσ
        hℓpos hMl1 hMlp hMpx hM5 hρ hΦ H1 H2 F hF Bset hBset)
    have : (2 * C₁ : ℝ) = 2 * C₁ := rfl
    exact hcore

end ABCarmichael

open ABCarmichael

theorem _root_.P2MRelease.sol_ABCarmichael_p186cu_zsum (c : ℕ) (hc : 1 ≤ c) (a : ℤ) (ha : a ≠ 0) (hca : IsCoprime (c : ℤ) a)
    (k₁ : ℕ) (hk₁ : 1 ≤ k₁) (r : ℤ) (hr : IsCoprime r (k₁ : ℤ)) (η : ℝ) (hη : 0 < η) (hη2 : η < 1 / 2)
    (M : ℝ → ℝ) (hM : ∀ x, M x = x ^ (1 / 2 - η : ℝ) / (2 * k₁)) (β : ℝ) (hβ0 : 0 < β) :
    ∃ κ Cd C₁ : ℝ, 0 < κ ∧ 0 ≤ Cd ∧ 0 ≤ C₁ ∧
      (∀ δ : ℝ, 0 < δ → ∀ᶠ x : ℝ in atTop,
        |(∑ m ∈ Finset.Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊, hWeight c a k₁ r m) - κ * Real.log 2| ≤ δ) ∧
      ∀ σ : ℝ, 0 < σ → σ < 1 / 2 - η → ∀ᶠ x : ℝ in atTop, ∀ ℓ : ℕ, ℓ.Prime → x ^ β < ℓ →
        ∑ n ∈ (Finset.Icc 1 ⌊x ^ (1 / 2 + η + σ)⌋₊).filter (fun n : ℕ => ℓ ∣ n),
          (((((Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun s : ℕ => (n : ℤ) * ⌊M x⌋₊ < (c : ℤ) * s - a ∧
          (c : ℤ) * s - a ≤ (n : ℤ) * ⌊2 * M x⌋₊)).card : ℕ) : ℝ) + x ^ (1 - σ)) * hWeight c a k₁ r n ≤
        1 / ((ℓ : ℝ) - 1) * ((x + 1) * (if (ℓ : ℝ) ≤ x ^ (1 / 2 + η - σ) then κ * Real.log 2 + σ else Cd) +
          x ^ (1 - σ) * (C₁ * Real.log x)) :=
  p186cu_zsum_aux c hc a ha hca k₁ hk₁ r hr η hη hη2 M hM β hβ0
