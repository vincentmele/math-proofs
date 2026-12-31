/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246m_exc`, Prove2Me theorem 1d1d7aca-4961-5800-a8e2-d23ad7ee7b02
  https://prove2.me/theorems/1d1d7aca-4961-5800-a8e2-d23ad7ee7b02
Submission 07a31e5a-494a-4c8d-a945-fd5ec0f1aaf1 by vincentmele,
  submitted 2026-12-29 17:47 UTC, accepted 2026-12-29 17:48 UTC.
Statement by vincentmele, published 2026-12-29 17:43 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 17:48 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246m_exc`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib

open Finset

namespace M32d

/-- The number of `k ≤ N` divisible by the square of some `ℓ ≥ m₀` is at most `N / (m₀ - 1)`. -/
private lemma sq_mult_card (N m₀ : ℕ) (hm : 2 ≤ m₀) :
    (((Finset.Icc 1 N).filter (fun k => ∃ ℓ ∈ Finset.Icc m₀ N, ℓ ^ 2 ∣ k)).card : ℝ) ≤
      (N : ℝ) / ((m₀ : ℝ) - 1) := by
  by_cases hN : m₀ ≤ N
  · have hsub : (Finset.Icc 1 N).filter (fun k => ∃ ℓ ∈ Finset.Icc m₀ N, ℓ ^ 2 ∣ k) ⊆
        (Finset.Icc m₀ N).biUnion (fun ℓ => (Finset.Ioc 0 N).filter (fun k => ℓ ^ 2 ∣ k)) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_Ioc] at hk ⊢
      obtain ⟨⟨h1, h2⟩, ℓ, hℓ, hd⟩ := hk
      exact ⟨ℓ, hℓ, ⟨by omega, h2⟩, hd⟩
    have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h2 : ∑ ℓ ∈ Finset.Icc m₀ N, ((Finset.Ioc 0 N).filter (fun k => ℓ ^ 2 ∣ k)).card =
        ∑ ℓ ∈ Finset.Icc m₀ N, N / ℓ ^ 2 := by
      apply Finset.sum_congr rfl
      intro ℓ _
      exact Nat.Ioc_filter_dvd_card_eq_div N (ℓ ^ 2)
    rw [h2] at h1
    have h3 : (((Finset.Icc 1 N).filter (fun k => ∃ ℓ ∈ Finset.Icc m₀ N, ℓ ^ 2 ∣ k)).card : ℝ) ≤
        ∑ ℓ ∈ Finset.Icc m₀ N, ((N / ℓ ^ 2 : ℕ) : ℝ) := by exact_mod_cast h1
    refine h3.trans ?_
    have h4 : ∀ ℓ ∈ Finset.Icc m₀ N, ((N / ℓ ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) * (((ℓ : ℝ) ^ 2)⁻¹) := by
      intro ℓ _
      rw [← div_eq_mul_inv]
      have := Nat.cast_div_le (α := ℝ) (m := N) (n := ℓ ^ 2)
      push_cast at this; exact this
    refine (Finset.sum_le_sum h4).trans ?_
    rw [← Finset.mul_sum]
    have hk : m₀ - 1 ≠ 0 := by omega
    have hIoc : Finset.Icc m₀ N = Finset.Ioc (m₀ - 1) N := by
      ext ℓ; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [hIoc]
    have h5 := sum_Ioc_inv_sq_le_sub (α := ℝ) hk (by omega : m₀ - 1 ≤ N)
    have h6 : ((m₀ - 1 : ℕ) : ℝ) = (m₀ : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [h6] at h5
    have hm' : (0 : ℝ) < (m₀ : ℝ) - 1 := by
      have : (2 : ℝ) ≤ m₀ := by exact_mod_cast hm
      linarith
    have hNN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
    calc (N : ℝ) * ∑ i ∈ Finset.Ioc (m₀ - 1) N, (((i : ℝ) ^ 2)⁻¹)
        ≤ (N : ℝ) * (((m₀ : ℝ) - 1)⁻¹ - (N : ℝ)⁻¹) := by gcongr
      _ ≤ (N : ℝ) * ((m₀ : ℝ) - 1)⁻¹ := by
          have : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.2 hNN
          nlinarith
      _ = (N : ℝ) / ((m₀ : ℝ) - 1) := by rw [div_eq_mul_inv]
  · have : (Finset.Icc 1 N).filter (fun k => ∃ ℓ ∈ Finset.Icc m₀ N, ℓ ^ 2 ∣ k) = ∅ := by
      apply Finset.filter_eq_empty_iff.2
      intro k _ ⟨ℓ, hℓ, _⟩
      simp only [Finset.mem_Icc] at hℓ; omega
    rw [this]
    have : (2 : ℝ) ≤ m₀ := by exact_mod_cast hm
    simp only [Finset.card_empty, Nat.cast_zero]
    apply div_nonneg (Nat.cast_nonneg _); linarith


private lemma exc_main (x ε : ℝ) (p K : ℕ) (b : ℤ) (hx : 1 ≤ x) (hε : 0 < ε) (hxε : 2 ≤ x ^ ε)
    (hp : p.Prime) :
    ({k : ℕ | 1 ≤ k ∧ (k : ℝ) ≤ x ∧ (k : ℤ) ≡ b [ZMOD ((2 * K : ℕ) : ℤ)] ∧
        (2 * p * k + 1).Prime ∧ x ^ ε ≤ (k.minFac : ℝ)}.ncard : ℝ) ≤
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun k : ℕ => (k : ℤ) ≡ b [ZMOD ((2 * K : ℕ) : ℤ)] ∧
        (2 * p * k + 1).Prime ∧ x ^ ε ≤ (k.minFac : ℝ) ∧ 1 < k ∧ ¬ p ∣ k ∧ Squarefree k)).card : ℝ)
        + 1 + x / p + 2 * x / x ^ ε := by
  set N := ⌊x⌋₊ with hN
  set m₀ := ⌈x ^ ε⌉₊ with hm₀
  have hxpos : 0 < x := by linarith
  have hxε0 : 0 < x ^ ε := by linarith
  have hm2 : 2 ≤ m₀ := by
    have h1 : x ^ ε ≤ (m₀ : ℝ) := Nat.le_ceil _
    have : (2 : ℝ) ≤ m₀ := hxε.trans h1
    exact_mod_cast this
  have hmr : x ^ ε ≤ (m₀ : ℝ) := Nat.le_ceil _
  classical
  set T := (Finset.Icc 1 N).filter (fun k : ℕ => (k : ℤ) ≡ b [ZMOD ((2 * K : ℕ) : ℤ)] ∧
        (2 * p * k + 1).Prime ∧ x ^ ε ≤ (k.minFac : ℝ) ∧ 1 < k ∧ ¬ p ∣ k ∧ Squarefree k) with hT
  set P := (Finset.Ioc 0 N).filter (fun k => p ∣ k) with hP
  set E := (Finset.Icc 1 N).filter (fun k => ∃ ℓ ∈ Finset.Icc m₀ N, ℓ ^ 2 ∣ k) with hE
  have hsub : {k : ℕ | 1 ≤ k ∧ (k : ℝ) ≤ x ∧ (k : ℤ) ≡ b [ZMOD ((2 * K : ℕ) : ℤ)] ∧
        (2 * p * k + 1).Prime ∧ x ^ ε ≤ (k.minFac : ℝ)} ⊆ ↑(T ∪ {1} ∪ P ∪ E) := by
    intro k hk
    obtain ⟨hk1, hkx, hkb, hkp, hkm⟩ := hk
    have hkN : k ≤ N := Nat.le_floor hkx
    simp only [Finset.coe_union, Finset.coe_singleton, Set.mem_union, Finset.mem_coe]
    by_cases h1 : k = 1
    · left; left; right; simp [h1]
    by_cases hpk : p ∣ k
    · left; right; rw [hP, Finset.mem_filter, Finset.mem_Ioc]; exact ⟨⟨by omega, hkN⟩, hpk⟩
    by_cases hsq : Squarefree k
    · left; left; left
      rw [hT, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hk1, hkN⟩, hkb, hkp, hkm, by omega, hpk, hsq⟩
    · right
      rw [hE, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨hk1, hkN⟩, ?_⟩
      rw [Nat.squarefree_iff_prime_squarefree] at hsq
      push_neg at hsq
      obtain ⟨ℓ, hℓ, hℓk⟩ := hsq
      have hℓ2 := hℓ.two_le
      have hmin : k.minFac ≤ ℓ := Nat.minFac_le_of_dvd hℓ2 ((dvd_mul_right ℓ ℓ).trans hℓk)
      have hmℓ : m₀ ≤ ℓ := by
        apply Nat.ceil_le.2
        have : (k.minFac : ℝ) ≤ ℓ := by exact_mod_cast hmin
        linarith
      have hℓN : ℓ ≤ N := by
        have := Nat.le_of_dvd (by omega) hℓk
        nlinarith
      exact ⟨ℓ, Finset.mem_Icc.2 ⟨hmℓ, hℓN⟩, by rw [sq]; exact hℓk⟩
  have hfin : (↑(T ∪ {1} ∪ P ∪ E) : Set ℕ).Finite := Finset.finite_toSet _
  have h1 := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_coe_finset] at h1
  have h2 : (T ∪ {1} ∪ P ∪ E).card ≤ T.card + 1 + P.card + E.card := by
    calc (T ∪ {1} ∪ P ∪ E).card ≤ (T ∪ {1} ∪ P).card + E.card := Finset.card_union_le _ _
      _ ≤ (T ∪ {1}).card + P.card + E.card := by
          gcongr; exact Finset.card_union_le _ _
      _ ≤ T.card + ({1} : Finset ℕ).card + P.card + E.card := by
          gcongr; exact Finset.card_union_le _ _
      _ = T.card + 1 + P.card + E.card := by simp
  have hPc : (P.card : ℝ) ≤ x / p := by
    rw [hP, Nat.Ioc_filter_dvd_card_eq_div]
    have := Nat.cast_div_le (α := ℝ) (m := N) (n := p)
    refine this.trans ?_
    have hNx : (N : ℝ) ≤ x := Nat.floor_le hxpos.le
    gcongr
  have hEc : (E.card : ℝ) ≤ 2 * x / x ^ ε := by
    have h := sq_mult_card N m₀ hm2
    refine h.trans ?_
    have hNx : (N : ℝ) ≤ x := Nat.floor_le hxpos.le
    have hm1 : x ^ ε / 2 ≤ (m₀ : ℝ) - 1 := by linarith
    have hm1pos : 0 < x ^ ε / 2 := by positivity
    calc (N : ℝ) / ((m₀ : ℝ) - 1) ≤ x / (x ^ ε / 2) := by
          apply div_le_div₀ hxpos.le hNx hm1pos hm1
      _ = 2 * x / x ^ ε := by field_simp
  have h1' : ((T ∪ {1} ∪ P ∪ E).card : ℝ) ≤ (T.card : ℝ) + 1 + P.card + E.card := by
    exact_mod_cast h2
  have h3 : ({k : ℕ | 1 ≤ k ∧ (k : ℝ) ≤ x ∧ (k : ℤ) ≡ b [ZMOD ((2 * K : ℕ) : ℤ)] ∧
        (2 * p * k + 1).Prime ∧ x ^ ε ≤ (k.minFac : ℝ)}.ncard : ℝ) ≤
        ((T ∪ {1} ∪ P ∪ E).card : ℝ) := by exact_mod_cast h1
  linarith

end M32d

open M32d in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246m_exc (x ε : ℝ) (p K : ℕ) (b : ℤ) (hx : 1 ≤ x) (hε : 0 < ε) (hxε : 2 ≤ x ^ ε)
    (hp : p.Prime) :
    ∃ T : Finset ℕ, (∀ k ∈ T, 1 ≤ k ∧ (k : ℝ) ≤ x ∧ (k : ℤ) ≡ b [ZMOD ((2 * K : ℕ) : ℤ)] ∧
        (2 * p * k + 1).Prime ∧ x ^ ε ≤ (k.minFac : ℝ) ∧ 1 < k ∧ ¬ p ∣ k ∧ Squarefree k) ∧
      ({k : ℕ | 1 ≤ k ∧ (k : ℝ) ≤ x ∧ (k : ℤ) ≡ b [ZMOD ((2 * K : ℕ) : ℤ)] ∧
        (2 * p * k + 1).Prime ∧ x ^ ε ≤ (k.minFac : ℝ)}.ncard : ℝ) ≤
        (T.card : ℝ) + 1 + x / p + 2 * x / x ^ ε := by
  refine ⟨(Finset.Icc 1 ⌊x⌋₊).filter (fun k : ℕ => (k : ℤ) ≡ b [ZMOD ((2 * K : ℕ) : ℤ)] ∧
        (2 * p * k + 1).Prime ∧ x ^ ε ≤ (k.minFac : ℝ) ∧ 1 < k ∧ ¬ p ∣ k ∧ Squarefree k), ?_,
    exc_main x ε p K b hx hε hxε hp⟩
  intro k hk
  rw [Finset.mem_filter, Finset.mem_Icc] at hk
  obtain ⟨⟨h1, h2⟩, h3⟩ := hk
  exact ⟨h1, (Nat.le_floor_iff (by linarith)).1 h2, h3⟩
