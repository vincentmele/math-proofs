/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246j_square_count`, Prove2Me theorem 770790ba-b26c-5d04-a27a-ec30091996f4
  https://prove2.me/theorems/770790ba-b26c-5d04-a27a-ec30091996f4
Submission 19613a8f-6cf2-4d37-a1df-429831aba279 by vincentmele,
  submitted 2026-12-30 18:10 UTC, accepted 2026-12-30 18:12 UTC.
Statement by vincentmele, published 2026-12-30 18:04 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 18:12 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246j_square_count`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib

namespace SQ1Sq

/-- For fixed `ℓ`, the primes `p ≤ N` with `ℓ² ∣ (p+1)/2` number at most `((N+1)/2)/ℓ²`. -/
private lemma card_B (N ℓ : ℕ) :
    ((Finset.range (N + 1)).filter (fun p => p.Prime ∧ ℓ ^ 2 ∣ (p + 1) / 2)).card ≤
      ((N + 1) / 2) / ℓ ^ 2 := by
  rw [← Nat.Ioc_filter_dvd_card_eq_div]
  apply Finset.card_le_card_of_injOn (fun p => (p + 1) / 2)
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hp
    simp only [Finset.coe_filter, Finset.mem_Ioc, Set.mem_setOf_eq]
    have := hp.2.1.two_le
    refine ⟨⟨by omega, by omega⟩, hp.2.2⟩
  · intro a ha b hb hab
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at ha hb
    simp only at hab
    have ha1 := ha.2.1.two_le
    have hb1 := hb.2.1.two_le
    have ha2 := ha.2.1.eq_two_or_odd
    have hb2 := hb.2.1.eq_two_or_odd
    omega

end SQ1Sq

open SQ1Sq in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246j_square_count (x z : ℝ) (hx : 0 ≤ x) (hz : 1 ≤ z) :
    ({p : ℕ | p.Prime ∧ (p : ℝ) ≤ x ∧ ∃ ℓ : ℕ, ℓ.Prime ∧ z ≤ (ℓ : ℝ) ∧ ℓ ^ 2 ∣ (p + 1) / 2}.ncard : ℝ) ≤
      (x + 1) / z := by
  classical
  set N : ℕ := ⌊x⌋₊ with hN
  set L : Finset ℕ := (Finset.Icc 1 N).filter (fun ℓ => z ≤ (ℓ : ℝ)) with hL
  set B : ℕ → Finset ℕ := fun ℓ =>
    (Finset.range (N + 1)).filter (fun p => p.Prime ∧ ℓ ^ 2 ∣ (p + 1) / 2) with hB
  have hsub : {p : ℕ | p.Prime ∧ (p : ℝ) ≤ x ∧ ∃ ℓ : ℕ, ℓ.Prime ∧ z ≤ (ℓ : ℝ) ∧ ℓ ^ 2 ∣ (p + 1) / 2} ⊆
      ↑(L.biUnion B) := by
    intro p hp
    obtain ⟨hpp, hpx, ℓ, hℓ, hzℓ, hdvd⟩ := hp
    have hpN : p ≤ N := Nat.le_floor hpx
    have hp2 := hpp.two_le
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨ℓ, ?_, ?_⟩
    · have hn0 : (p + 1) / 2 ≠ 0 := by omega
      have hle : ℓ ^ 2 ≤ (p + 1) / 2 := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd
      have hℓ1 : 1 ≤ ℓ := hℓ.one_lt.le
      have : ℓ ≤ ℓ ^ 2 := by nlinarith
      simp only [hL, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hℓ1, by omega⟩, hzℓ⟩
    · simp only [hB, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hpp, hdvd⟩
  have hcard : ({p : ℕ | p.Prime ∧ (p : ℝ) ≤ x ∧ ∃ ℓ : ℕ, ℓ.Prime ∧ z ≤ (ℓ : ℝ) ∧
      ℓ ^ 2 ∣ (p + 1) / 2}.ncard) ≤ ∑ ℓ ∈ L, (B ℓ).card := by
    calc _ ≤ (L.biUnion B).card := by
          rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ ≤ ∑ ℓ ∈ L, (B ℓ).card := Finset.card_biUnion_le
  have hz0 : 0 < z := by linarith
  have hBℓ : ∀ ℓ ∈ L, ((B ℓ).card : ℝ) ≤ ((x + 1) / 2) * ((ℓ : ℝ) ^ 2)⁻¹ := by
    intro ℓ hℓ
    have h1 := card_B N ℓ
    have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1).1
    have hℓpos : (0 : ℝ) < (ℓ : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ1
      positivity
    calc ((B ℓ).card : ℝ) ≤ ((((N + 1) / 2) / ℓ ^ 2 : ℕ) : ℝ) := by exact_mod_cast h1
      _ ≤ (((N + 1) / 2 : ℕ) : ℝ) / ((ℓ ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
      _ ≤ ((x + 1) / 2) / (ℓ : ℝ) ^ 2 := by
          push_cast
          apply div_le_div_of_nonneg_right _ hℓpos.le
          calc (((N + 1) / 2 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) / 2 := by exact_mod_cast Nat.cast_div_le
            _ ≤ (x + 1) / 2 := by
                apply div_le_div_of_nonneg_right _ (by norm_num)
                have hNx : (N : ℝ) ≤ x := Nat.floor_le hx
                push_cast
                linarith
      _ = ((x + 1) / 2) * ((ℓ : ℝ) ^ 2)⁻¹ := by ring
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
  have hx1 : 0 ≤ (x + 1) / 2 := by linarith
  calc ({p : ℕ | p.Prime ∧ (p : ℝ) ≤ x ∧ ∃ ℓ : ℕ, ℓ.Prime ∧ z ≤ (ℓ : ℝ) ∧
        ℓ ^ 2 ∣ (p + 1) / 2}.ncard : ℝ) ≤ ∑ ℓ ∈ L, ((B ℓ).card : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ ℓ ∈ L, ((x + 1) / 2) * ((ℓ : ℝ) ^ 2)⁻¹ := by gcongr with ℓ hℓ; exact hBℓ ℓ hℓ
    _ = ((x + 1) / 2) * ∑ ℓ ∈ L, ((ℓ : ℝ) ^ 2)⁻¹ := by rw [Finset.mul_sum]
    _ ≤ ((x + 1) / 2) * (2 / z) := by gcongr
    _ = (x + 1) / z := by field_simp
