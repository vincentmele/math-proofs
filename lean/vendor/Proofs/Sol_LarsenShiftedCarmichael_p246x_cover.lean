/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246x_cover`, Prove2Me theorem 41b730dd-c1e0-50cc-a87b-32e036529402
  https://prove2.me/theorems/41b730dd-c1e0-50cc-a87b-32e036529402
Submission a339737e-6df9-4e91-b6cc-4cf7020bc612 by vincentmele,
  submitted 2026-12-30 00:38 UTC, accepted 2026-12-30 00:40 UTC.
Statement by vincentmele, published 2026-12-30 00:32 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 00:40 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246x_cover`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_p246x_lemma14

/-!
The covering property. If `k` is badly covered, with a set `S` of residues, `R |S| ≤ k ≤ x`, holding `≥ η|B|`
elements of `B`, then by Cauchy–Schwarz `(η|B|)² ≤ (∑_{a ∈ S} N_a)² ≤ |S| ∑_{a ∈ S} N_a² ≤ (x / R) ∑_{a < k} N_a²`,
where `N_a = #{b ∈ B : b ≡ a (k)}`. Summing over the badly covered `k` and applying Larsen's Lemma 14
(`p246x_lemma14`) gives the bound.
-/

open LarsenShiftedCarmichael Finset

open Classical in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246x_cover (z : ℝ) (hz : 1 < z) (K B : Finset ℕ)
    (hK : ∀ k ∈ K, 0 < k ∧ Even k ∧ ∀ p : ℕ, p.Prime → p ∣ k / 2 → z < p)
    (Bb : ℝ) (hB : ∀ b ∈ B, 0 < b ∧ (b : ℝ) < Bb) (x R η : ℝ) (hx : 0 ≤ x)
    (hKx : ∀ k ∈ K, (k : ℝ) ≤ x) (hR : 0 < R) (hη : 0 < η) :
    ((K.filter fun k => ∃ S ⊆ Finset.range k, R * (S.card : ℝ) ≤ k ∧
        η * (B.card : ℝ) ≤ ((B.filter fun b => b % k ∈ S).card : ℝ)).card : ℝ) *
        (η ^ 2 * (B.card : ℝ) ^ 2 * R) ≤
      x * ((K.card : ℝ) * B.card + Bb ^ (Real.log 2 / Real.log z) * (B.card : ℝ) ^ 2) := by
  set bad := K.filter fun k => ∃ S ⊆ Finset.range k, R * (S.card : ℝ) ≤ k ∧
        η * (B.card : ℝ) ≤ ((B.filter fun b => b % k ∈ S).card : ℝ) with hbad
  set Q : ℕ → ℝ := fun k => ∑ a ∈ Finset.range k, (((B.filter fun b => b % k = a).card : ℕ) : ℝ) ^ 2 with hQ
  have hQnn : ∀ k, 0 ≤ Q k := fun k => sum_nonneg (fun a _ => sq_nonneg _)
  -- one badly covered modulus
  have hone : ∀ k ∈ bad, η ^ 2 * (B.card : ℝ) ^ 2 * R ≤ x * Q k := by
    intro k hk
    rw [hbad, mem_filter] at hk
    obtain ⟨hkK, S, hSk, hRS, hηS⟩ := hk
    have hk0 : 0 < k := (hK k hkK).1
    -- #{b : b % k ∈ S} = ∑_{a ∈ S} N_a
    have hfib : ((B.filter fun b => b % k ∈ S).card : ℝ) =
        ∑ a ∈ S, (((B.filter fun b => b % k = a).card : ℕ) : ℝ) := by
      have h := card_eq_sum_card_fiberwise (f := fun b => b % k) (s := B.filter fun b => b % k ∈ S) (t := S)
        (by intro b hb; simp only [coe_filter, Set.mem_setOf_eq] at hb; exact hb.2)
      rw [h, Nat.cast_sum]
      apply sum_congr rfl
      intro a ha
      congr 2
      ext b
      simp only [mem_filter]
      constructor
      · rintro ⟨⟨hb, _⟩, hba⟩; exact ⟨hb, hba⟩
      · rintro ⟨hb, hba⟩; exact ⟨⟨hb, by rw [hba]; exact ha⟩, hba⟩
    have hCS := sq_sum_le_card_mul_sum_sq (s := S) (f := fun a => (((B.filter fun b => b % k = a).card : ℕ) : ℝ))
    have hsub : ∑ a ∈ S, (((B.filter fun b => b % k = a).card : ℕ) : ℝ) ^ 2 ≤ Q k := by
      rw [hQ]
      exact sum_le_sum_of_subset_of_nonneg hSk (fun a _ _ => sq_nonneg _)
    have hηB : 0 ≤ η * (B.card : ℝ) := by positivity
    have h1 : (η * (B.card : ℝ)) ^ 2 ≤ (S.card : ℝ) * Q k := by
      calc (η * (B.card : ℝ)) ^ 2 ≤ (∑ a ∈ S, (((B.filter fun b => b % k = a).card : ℕ) : ℝ)) ^ 2 := by
            rw [← hfib]; exact pow_le_pow_left₀ hηB hηS 2
        _ ≤ (S.card : ℝ) * ∑ a ∈ S, (((B.filter fun b => b % k = a).card : ℕ) : ℝ) ^ 2 := hCS
        _ ≤ (S.card : ℝ) * Q k := mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _)
    have hkx : (k : ℝ) ≤ x := hKx k hkK
    have h2 : R * (S.card : ℝ) * Q k ≤ x * Q k :=
      mul_le_mul_of_nonneg_right (hRS.trans hkx) (hQnn k)
    calc η ^ 2 * (B.card : ℝ) ^ 2 * R = R * (η * (B.card : ℝ)) ^ 2 := by ring
      _ ≤ R * ((S.card : ℝ) * Q k) := mul_le_mul_of_nonneg_left h1 hR.le
      _ = R * (S.card : ℝ) * Q k := by ring
      _ ≤ x * Q k := h2
  have hL14 := LarsenShiftedCarmichael.p246x_lemma14 z hz K B hK Bb hB
  calc (bad.card : ℝ) * (η ^ 2 * (B.card : ℝ) ^ 2 * R) = ∑ k ∈ bad, η ^ 2 * (B.card : ℝ) ^ 2 * R := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ bad, x * Q k := sum_le_sum hone
    _ ≤ ∑ k ∈ K, x * Q k :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun k _ _ => mul_nonneg hx (hQnn k))
    _ = x * ∑ k ∈ K, Q k := by rw [mul_sum]
    _ ≤ x * ((K.card : ℝ) * B.card + Bb ^ (Real.log 2 / Real.log z) * (B.card : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hL14 hx
