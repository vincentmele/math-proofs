/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichaelOmega.p212d_main_term`, Prove2Me theorem a85086ab-5c96-58bc-b71b-f33ae7134998
  https://prove2.me/theorems/a85086ab-5c96-58bc-b71b-f33ae7134998
Submission c5a0ca88-0777-4b91-9c31-18d187016e1d by vincentmele,
  submitted 2026-12-25 00:46 UTC, accepted 2026-12-25 00:47 UTC.
Statement by vincentmele, published 2026-12-25 00:34 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-25 00:47 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichaelOmega_p212d_main_term`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Theorems.Thm_ABCarmichaelOmega_binomial_mode
import Theorems.Thm_mme_two_pow_le_succ_mul_central_choose
open ABCarmichael

theorem _root_.P2MRelease.sol_ABCarmichaelOmega_p212d_main_term {k : ℕ} (P' : Finset ℕ) (qs : Fin k → ℕ) (m : ℕ) (hm : 1 ≤ m)
    (hmn : m < P'.card) (ρ : ℝ) (hρ : ρ = (m : ℝ) / P'.card) :
    3 / (20 * ((k : ℝ) + 1) * Real.sqrt m) ≤
      ABCarmichaelOmega.subsetProductSizeProb P' qs ρ 1 0 (m + k / 2) := by
  classical
  have hcard0 : (0 : ℝ) < P'.card := by exact_mod_cast (by omega : 0 < P'.card)
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have hρ1 : ρ ≤ 1 := by rw [hρ, div_le_one hcard0]; exact_mod_cast hmn.le
  have h1ρ : 0 ≤ 1 - ρ := by linarith
  have hb : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
  have hsq : (0 : ℝ) < Real.sqrt m := Real.sqrt_pos.2 (by exact_mod_cast hm)
  have hsq' : Real.sqrt m ≠ 0 := hsq.ne'
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hBsum : ∑ B ∈ P'.powerset,
      (if B.card = m then ρ ^ B.card * (1 - ρ) ^ (P'.card - B.card) else 0) =
      (P'.card.choose m : ℝ) * ρ ^ m * (1 - ρ) ^ (P'.card - m) := by
    rw [← Finset.sum_filter, ← Finset.powersetCard_eq_filter]
    calc ∑ B ∈ P'.powersetCard m, ρ ^ B.card * (1 - ρ) ^ (P'.card - B.card)
        = ∑ B ∈ P'.powersetCard m, ρ ^ m * (1 - ρ) ^ (P'.card - m) :=
          Finset.sum_congr rfl fun B hB => by rw [(Finset.mem_powersetCard.1 hB).2]
      _ = _ := by rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]; ring
  have hKsum : ∑ K ∈ (Finset.univ : Finset (Fin k)).powerset,
      (if K.card = k / 2 then (1 / 2 : ℝ) ^ k else 0) =
      (k.choose (k / 2) : ℝ) * (1 / 2 : ℝ) ^ k := by
    rw [← Finset.sum_filter, ← Finset.powersetCard_eq_filter, Finset.sum_const,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hbm := ABCarmichaelOmega.binomial_mode P'.card m hm hmn
  rw [← hρ] at hbm
  have hcen : (1 : ℝ) / ((k : ℝ) + 1) ≤ (k.choose (k / 2) : ℝ) * (1 / 2 : ℝ) ^ k := by
    have h := mme_two_pow_le_succ_mul_central_choose k
    have h' : (2 : ℝ) ^ k ≤ ((k : ℝ) + 1) * (k.choose (k / 2) : ℝ) := by exact_mod_cast h
    rw [div_le_iff₀ (by positivity)]
    have h2 : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
    have h3 := mul_le_mul_of_nonneg_right h' hb
    linarith
  have hA0 : 0 ≤ (P'.card.choose m : ℝ) * ρ ^ m * (1 - ρ) ^ (P'.card - m) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hρ0 _)) (pow_nonneg h1ρ _)
  have hK0 : 0 ≤ (k.choose (k / 2) : ℝ) * (1 / 2 : ℝ) ^ k := by positivity
  have hprod : 3 / (20 * ((k : ℝ) + 1) * Real.sqrt m) ≤
      ((P'.card.choose m : ℝ) * ρ ^ m * (1 - ρ) ^ (P'.card - m)) *
        ((k.choose (k / 2) : ℝ) * (1 / 2 : ℝ) ^ k) := by
    calc 3 / (20 * ((k : ℝ) + 1) * Real.sqrt m)
        = 3 / (20 * Real.sqrt m) * (1 / ((k : ℝ) + 1)) := by
          first | ring1 | field_simp
      _ ≤ _ := mul_le_mul hbm hcen (by positivity) hA0
  unfold ABCarmichaelOmega.subsetProductSizeProb
  calc 3 / (20 * ((k : ℝ) + 1) * Real.sqrt m)
      ≤ ((P'.card.choose m : ℝ) * ρ ^ m * (1 - ρ) ^ (P'.card - m)) *
        ((k.choose (k / 2) : ℝ) * (1 / 2 : ℝ) ^ k) := hprod
    _ = (∑ B ∈ P'.powerset,
          (if B.card = m then ρ ^ B.card * (1 - ρ) ^ (P'.card - B.card) else 0)) *
        (∑ K ∈ (Finset.univ : Finset (Fin k)).powerset,
          (if K.card = k / 2 then (1 / 2 : ℝ) ^ k else 0)) := by rw [hBsum, hKsum]
    _ = ∑ B ∈ P'.powerset, ∑ K ∈ (Finset.univ : Finset (Fin k)).powerset,
          (if B.card = m ∧ K.card = k / 2 then
            ρ ^ B.card * (1 - ρ) ^ (P'.card - B.card) * (1 / 2 : ℝ) ^ k else 0) := by
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun K _ => ?_
        by_cases h1 : B.card = m <;> by_cases h2 : K.card = k / 2 <;> simp [h1, h2]
    _ ≤ _ := by
        refine Finset.sum_le_sum fun B _ => Finset.sum_le_sum fun K _ => ?_
        by_cases h : B.card = m ∧ K.card = k / 2
        · obtain ⟨h1, h2⟩ := h
          have hs : B.card + K.card = m + k / 2 := by omega
          have hz : (((∏ p ∈ B, p) * ∏ j ∈ K, qs j : ℕ) : ZMod 1) = ((0 : ℤ) : ZMod 1) :=
            Subsingleton.elim _ _
          exact le_of_eq (by rw [if_pos (And.intro h1 h2), if_pos (And.intro hz hs)])
        · rw [if_neg h]
          exact ite_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hρ0 _) (pow_nonneg h1ρ _)) hb) le_rfl
