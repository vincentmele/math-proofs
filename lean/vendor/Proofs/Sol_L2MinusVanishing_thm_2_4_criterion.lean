/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.thm_2_4_criterion`, Prove2Me theorem cf8547a5-c561-53c6-ac65-caf857899b8e
  https://prove2.me/theorems/cf8547a5-c561-53c6-ac65-caf857899b8e
Submission aa0c50c4-d86a-4f05-b27a-a2f6a00c5537 by vincentmele,
  submitted 2026-12-27 02:27 UTC, accepted 2026-12-27 02:27 UTC.
Statement by vincentmele, published 2026-12-26 20:13 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 02:27 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_thm_2_4_criterion`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import Theorems.Thm_L2MinusVanishing_lemma_2_2_expansion

open L2MinusVanishing

namespace P245BCrit

private lemma comb (O : Finset ℕ) (u v : ℕ → ℤ) (hu : ∀ p ∈ O, 0 ≤ u p) (hv : ∀ p ∈ O, 0 ≤ v p) :
    (∃ S ∈ O.powerset.filter (fun S => Odd S.card), (∀ p ∈ S, 0 < v p) ∧ ∀ p ∈ O \ S, 0 < u p) ↔
      (∀ p ∈ O, 0 < u p + v p) ∧
        ((∃ p ∈ O, 0 < u p ∧ 0 < v p) ∨ Odd (O.filter (fun p => 0 < v p)).card) := by
  classical
  constructor
  · rintro ⟨S, hS, hSv, hSu⟩
    rw [Finset.mem_filter, Finset.mem_powerset] at hS
    obtain ⟨hSO, hodd⟩ := hS
    refine ⟨fun p hp => ?_, ?_⟩
    · by_cases h : p ∈ S
      · have := hSv p h; have := hu p hp; omega
      · have := hSu p (Finset.mem_sdiff.2 ⟨hp, h⟩); have := hv p hp; omega
    · by_cases hfree : ∃ p ∈ O, 0 < u p ∧ 0 < v p
      · exact Or.inl hfree
      · right
        have : O.filter (fun p => 0 < v p) = S := by
          ext p
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hp, hpv⟩
            by_contra hnS
            exact hfree ⟨p, hp, hSu p (Finset.mem_sdiff.2 ⟨hp, hnS⟩), hpv⟩
          · intro hp; exact ⟨hSO hp, hSv p hp⟩
        rw [this]; exact hodd
  · rintro ⟨hall, hfree | hodd⟩
    · obtain ⟨p₀, hp₀, hu0, hv0⟩ := hfree
      set I := O.filter (fun p => u p = 0) with hI
      have hIv : ∀ p ∈ I, 0 < v p := by
        intro p hp
        rw [hI, Finset.mem_filter] at hp
        have := hall p hp.1; have := hp.2; omega
      have hp₀I : p₀ ∉ I := by
        rw [hI, Finset.mem_filter]; omega
      have hIO : I ⊆ O := Finset.filter_subset _ _
      by_cases hIodd : Odd I.card
      · refine ⟨I, ?_, hIv, fun p hp => ?_⟩
        · rw [Finset.mem_filter, Finset.mem_powerset]; exact ⟨hIO, hIodd⟩
        · rw [Finset.mem_sdiff] at hp
          have hp1 : ¬ (u p = 0) := fun h => hp.2 (by rw [hI, Finset.mem_filter]; exact ⟨hp.1, h⟩)
          have := hu p hp.1; omega
      · have heven : Even I.card := Nat.not_odd_iff_even.mp hIodd
        refine ⟨insert p₀ I, ?_, ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_powerset]
          refine ⟨Finset.insert_subset hp₀ hIO, ?_⟩
          rw [Finset.card_insert_of_notMem hp₀I]; exact heven.add_one
        · intro p hp
          rcases Finset.mem_insert.1 hp with rfl | hp
          · exact hv0
          · exact hIv p hp
        · intro p hp
          rw [Finset.mem_sdiff, Finset.mem_insert] at hp
          push Not at hp
          have hp1 : ¬ (u p = 0) := fun h => hp.2.2 (by rw [hI, Finset.mem_filter]; exact ⟨hp.1, h⟩)
          have := hu p hp.1; omega
    · refine ⟨O.filter (fun p => 0 < v p), ?_, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_powerset]; exact ⟨Finset.filter_subset _ _, hodd⟩
      · intro p hp; exact (Finset.mem_filter.1 hp).2
      · intro p hp
        rw [Finset.mem_sdiff, Finset.mem_filter] at hp
        have h1 := hall p hp.1
        have h2 := hv p hp.1
        have h3 : ¬ 0 < v p := fun h => hp.2 ⟨hp.1, h⟩
        omega

end P245BCrit

open P245BCrit in
theorem _root_.P2MRelease.sol_L2MinusVanishing_thm_2_4_criterion (n : ℕ) (hn : IsOddComposite n) :
    L2minus n ≠ 0 ↔
      (∀ p ∈ n.primeFactors, 0 < uP n p + vP n p) ∧
        ((∃ p ∈ Opart n, 0 < uP n p ∧ 0 < vP n p) ∨
          Odd ((Opart n).filter (fun p : ℕ => 0 < vP n p)).card) := by
  classical
  obtain ⟨hL, hb⟩ := lemma_2_2_expansion n hn
  have hnn : ∀ p ∈ n.primeFactors, 0 ≤ uP n p ∧ 0 ≤ vP n p :=
    fun p hp => ⟨(hb p hp).2.2.1, (hb p hp).2.2.2⟩
  have hE : Epart n ⊆ n.primeFactors := Finset.filter_subset _ _
  have hO : Opart n ⊆ n.primeFactors := Finset.filter_subset _ _
  have hsplit : ∀ p ∈ n.primeFactors, p ∈ Epart n ∨ p ∈ Opart n := by
    intro p hp
    rcases Nat.even_or_odd (n.factorization p) with h | h
    · exact Or.inl (Finset.mem_filter.2 ⟨hp, h⟩)
    · exact Or.inr (Finset.mem_filter.2 ⟨hp, h⟩)
  have hLne : L2minus n ≠ 0 ↔ (∏ p ∈ Epart n, (uP n p + vP n p)) ≠ 0 ∧
      (∑ S ∈ (Opart n).powerset.filter (fun S => Odd S.card),
        (∏ p ∈ S, vP n p) * ∏ p ∈ Opart n \ S, uP n p) ≠ 0 := by
    have h1 : L2minus n ≠ 0 ↔ (L2minus n : ℤ) ≠ 0 := by simp
    rw [h1, hL, mul_ne_zero_iff]
  have hX : (∏ p ∈ Epart n, (uP n p + vP n p)) ≠ 0 ↔ ∀ p ∈ Epart n, 0 < uP n p + vP n p := by
    rw [Finset.prod_ne_zero_iff]
    refine forall₂_congr (fun p hp => ?_)
    have := hnn p (hE hp)
    omega
  have hW : (∑ S ∈ (Opart n).powerset.filter (fun S => Odd S.card),
        (∏ p ∈ S, vP n p) * ∏ p ∈ Opart n \ S, uP n p) ≠ 0 ↔
      ∃ S ∈ (Opart n).powerset.filter (fun S => Odd S.card),
        (∀ p ∈ S, 0 < vP n p) ∧ ∀ p ∈ Opart n \ S, 0 < uP n p := by
    have hnonneg : ∀ S ∈ (Opart n).powerset.filter (fun S => Odd S.card),
        0 ≤ (∏ p ∈ S, vP n p) * ∏ p ∈ Opart n \ S, uP n p := by
      intro S hS
      rw [Finset.mem_filter, Finset.mem_powerset] at hS
      refine mul_nonneg (Finset.prod_nonneg fun p hp => (hnn p (hO (hS.1 hp))).2)
        (Finset.prod_nonneg fun p hp => (hnn p (hO (Finset.mem_sdiff.1 hp).1)).1)
    rw [Ne, Finset.sum_eq_zero_iff_of_nonneg hnonneg]
    push Not
    refine exists_congr (fun S => and_congr_right (fun hS => ?_))
    rw [Finset.mem_filter, Finset.mem_powerset] at hS
    rw [mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.prod_ne_zero_iff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun p hp => ?_, fun p hp => ?_⟩
      · have := (hnn p (hO (hS.1 hp))).2; have := h1 p hp; omega
      · have := (hnn p (hO (Finset.mem_sdiff.1 hp).1)).1; have := h2 p hp; omega
    · rintro ⟨h1, h2⟩
      exact ⟨fun p hp => (h1 p hp).ne', fun p hp => (h2 p hp).ne'⟩
  rw [hLne, hX, hW, comb (Opart n) (uP n) (vP n) (fun p hp => (hnn p (hO hp)).1)
    (fun p hp => (hnn p (hO hp)).2)]
  constructor
  · rintro ⟨hE', hO'⟩
    refine ⟨fun p hp => ?_, hO'.2⟩
    rcases hsplit p hp with h | h
    · exact hE' p h
    · exact hO'.1 p h
  · rintro ⟨hall, h2⟩
    exact ⟨fun p hp => hall p (hE hp), fun p hp => hall p (hO hp), h2⟩
