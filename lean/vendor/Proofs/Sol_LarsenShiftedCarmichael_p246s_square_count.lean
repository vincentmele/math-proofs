/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246s_square_count`, Prove2Me theorem ac64dc8a-3bba-584d-a306-ff53354945d5
  https://prove2.me/theorems/ac64dc8a-3bba-584d-a306-ff53354945d5
Submission a8430e5b-3e2b-4050-9534-94fa088075f5 by vincentmele,
  submitted 2026-12-29 23:21 UTC, accepted 2026-12-29 23:22 UTC.
Statement by vincentmele, published 2026-12-29 23:12 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 23:22 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246s_square_count`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib

namespace S6Sq

/-- For fixed `ℓ`, the primes `3 ≤ p ≤ N` with `ℓ² ∣ (p-1)/2` number at most `(N/2)/ℓ²`. -/
private lemma card_B (N ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ((Finset.range (N + 1)).filter (fun p => p.Prime ∧ 3 ≤ p ∧ ℓ ^ 2 ∣ (p - 1) / 2)).card ≤
      (N / 2) / ℓ ^ 2 := by
  rw [← Nat.Ioc_filter_dvd_card_eq_div]
  apply Finset.card_le_card_of_injOn (fun p => (p - 1) / 2)
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hp
    simp only [Finset.coe_filter, Finset.mem_Ioc, Set.mem_setOf_eq]
    refine ⟨⟨by omega, by omega⟩, hp.2.2.2⟩
  · intro a ha b hb hab
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at ha hb
    simp only at hab
    have ha2 := ha.2.1.odd_of_ne_two (by omega)
    have hb2 := hb.2.1.odd_of_ne_two (by omega)
    rw [Nat.odd_iff] at ha2 hb2
    omega

end S6Sq

open S6Sq in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246s_square_count (x z : ℝ) (hx : 0 ≤ x) (hz : 1 ≤ z) :
    ({p : ℕ | p.Prime ∧ (p : ℝ) ≤ x ∧ ∃ ℓ : ℕ, ℓ.Prime ∧ z ≤ (ℓ : ℝ) ∧ ℓ ^ 2 ∣ (p - 1) / 2}.ncard : ℝ) ≤
      x / z + 1 := by
  classical
  set N : ℕ := ⌊x⌋₊ with hN
  set L : Finset ℕ := (Finset.Icc 1 N).filter (fun ℓ => z ≤ (ℓ : ℝ)) with hL
  set B : ℕ → Finset ℕ := fun ℓ =>
    (Finset.range (N + 1)).filter (fun p => p.Prime ∧ 3 ≤ p ∧ ℓ ^ 2 ∣ (p - 1) / 2) with hB
  have hsub : {p : ℕ | p.Prime ∧ (p : ℝ) ≤ x ∧ ∃ ℓ : ℕ, ℓ.Prime ∧ z ≤ (ℓ : ℝ) ∧ ℓ ^ 2 ∣ (p - 1) / 2} ⊆
      ↑(insert 2 (L.biUnion B)) := by
    intro p hp
    obtain ⟨hpp, hpx, ℓ, hℓ, hzℓ, hdvd⟩ := hp
    have hpN : p ≤ N := Nat.le_floor hpx
    by_cases h2 : p = 2
    · simp [h2]
    have hp3 : 3 ≤ p := by have := hpp.two_le; omega
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_biUnion]
    right
    refine ⟨ℓ, ?_, ?_⟩
    · have hn0 : (p - 1) / 2 ≠ 0 := by omega
      have hle : ℓ ^ 2 ≤ (p - 1) / 2 := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd
      have hℓ1 : 1 ≤ ℓ := hℓ.one_lt.le
      have : ℓ ≤ ℓ ^ 2 := by nlinarith
      simp only [hL, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hℓ1, by omega⟩, hzℓ⟩
    · simp only [hB, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hpp, hp3, hdvd⟩
  have hcard : ({p : ℕ | p.Prime ∧ (p : ℝ) ≤ x ∧ ∃ ℓ : ℕ, ℓ.Prime ∧ z ≤ (ℓ : ℝ) ∧
      ℓ ^ 2 ∣ (p - 1) / 2}.ncard) ≤ 1 + ∑ ℓ ∈ L, (B ℓ).card := by
    calc _ ≤ (insert 2 (L.biUnion B)).card := by
          rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ ≤ (L.biUnion B).card + 1 := Finset.card_insert_le _ _
      _ ≤ (∑ ℓ ∈ L, (B ℓ).card) + 1 := by gcongr; exact Finset.card_biUnion_le
      _ = 1 + ∑ ℓ ∈ L, (B ℓ).card := by ring
  have hz0 : 0 < z := by linarith
  have hBℓ : ∀ ℓ ∈ L, ((B ℓ).card : ℝ) ≤ (x / 2) * ((ℓ : ℝ) ^ 2)⁻¹ := by
    intro ℓ hℓ
    have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1).1
    have h1 := card_B N ℓ hℓ1
    have hℓpos : (0 : ℝ) < (ℓ : ℝ) ^ 2 := by positivity
    calc ((B ℓ).card : ℝ) ≤ (((N / 2) / ℓ ^ 2 : ℕ) : ℝ) := by exact_mod_cast h1
      _ ≤ ((N / 2 : ℕ) : ℝ) / ((ℓ ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
      _ ≤ (x / 2) / (ℓ : ℝ) ^ 2 := by
          push_cast
          apply div_le_div_of_nonneg_right _ hℓpos.le
          calc ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) / 2 := by exact_mod_cast Nat.cast_div_le
            _ ≤ x / 2 := by
                apply div_le_div_of_nonneg_right _ (by norm_num); exact Nat.floor_le hx
      _ = (x / 2) * ((ℓ : ℝ) ^ 2)⁻¹ := by ring
  set k : ℕ := ⌈z⌉₊ - 1 with hk
  have hzc : (1 : ℕ) ≤ ⌈z⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    rw [Ne, Nat.ceil_eq_zero]; linarith)
  have hLsub : L ⊆ Finset.Ioo k (N + 1) := by
    intro ℓ hℓ
    simp only [hL, Finset.mem_filter, Finset.mem_Icc] at hℓ
    rw [Finset.mem_Ioo]
    have : ⌈z⌉₊ ≤ ℓ := Nat.ceil_le.mpr hℓ.2
    omega
  have hsumsq : ∑ ℓ ∈ L, ((ℓ : ℝ) ^ 2)⁻¹ ≤ 2 / z := by
    calc ∑ ℓ ∈ L, ((ℓ : ℝ) ^ 2)⁻¹ ≤ ∑ i ∈ Finset.Ioo k (N + 1), ((i : ℝ) ^ 2)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hLsub (fun i _ _ => by positivity)
      _ ≤ 2 / ((k : ℝ) + 1) := sum_Ioo_inv_sq_le k (N + 1)
      _ = 2 / (⌈z⌉₊ : ℝ) := by
          congr 1; rw [hk]; push_cast [Nat.cast_sub hzc]; ring
      _ ≤ 2 / z := div_le_div_of_nonneg_left (by norm_num) hz0 (Nat.le_ceil z)
  calc ({p : ℕ | p.Prime ∧ (p : ℝ) ≤ x ∧ ∃ ℓ : ℕ, ℓ.Prime ∧ z ≤ (ℓ : ℝ) ∧
        ℓ ^ 2 ∣ (p - 1) / 2}.ncard : ℝ) ≤ 1 + ∑ ℓ ∈ L, ((B ℓ).card : ℝ) := by exact_mod_cast hcard
    _ ≤ 1 + ∑ ℓ ∈ L, (x / 2) * ((ℓ : ℝ) ^ 2)⁻¹ := by gcongr with ℓ hℓ; exact hBℓ ℓ hℓ
    _ = 1 + (x / 2) * ∑ ℓ ∈ L, ((ℓ : ℝ) ^ 2)⁻¹ := by rw [Finset.mul_sum]
    _ ≤ 1 + (x / 2) * (2 / z) := by gcongr
    _ = x / z + 1 := by field_simp; ring
