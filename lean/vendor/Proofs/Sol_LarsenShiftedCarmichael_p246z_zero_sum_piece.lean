/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246z_zero_sum_piece`, Prove2Me theorem a4165def-3fbd-57c0-aa00-aebf2f6fa1ee
  https://prove2.me/theorems/a4165def-3fbd-57c0-aa00-aebf2f6fa1ee
Submission 91b67acc-9a30-4e10-8c61-0cf63a760da4 by vincentmele,
  submitted 2026-12-30 03:00 UTC, accepted 2026-12-30 03:02 UTC.
Statement by vincentmele, published 2026-12-30 03:00 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 03:02 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246z_zero_sum_piece`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

/-!
Zero-sum pieces: in a group in which every sequence of `D` elements has a non-empty zero-sum subsequence, every
`J`-element set `T` of indices with `a + D ≤ J` contains a subset `B` with `a ≤ |B| < a + D` and `∏_{p ∈ B} g p = 1`.
Start from `B = ∅` and, while `|B| < a`, find among `D` unused indices a non-empty zero-sum subset (it has at most `D`
elements) and add it to `B`; at least `|T| - |B| > D` indices are unused as long as `|B| < a`. The family
`(B_T)_T` is obtained by choice.
-/

open Finset

namespace P246zZS

private lemma exists_piece {Γ : Type} [CommGroup Γ] (D : ℕ)
    (hzs : ∀ n : ℕ, D ≤ n → ∀ s : Fin n → Γ, ∃ I : Finset (Fin n), I.Nonempty ∧ ∏ i ∈ I, s i = 1)
    (g : ℕ → Γ) (a : ℕ) (T : Finset ℕ) (hT : a + D ≤ T.card) :
    ∀ n : ℕ, ∀ B : Finset ℕ, B ⊆ T → ∏ p ∈ B, g p = 1 → B.card < a + D → a ≤ B.card + n →
      ∃ B' : Finset ℕ, B' ⊆ T ∧ a ≤ B'.card ∧ B'.card < a + D ∧ ∏ p ∈ B', g p = 1 := by
  intro n
  induction n with
  | zero =>
    intro B hB h1 h2 h3
    exact ⟨B, hB, by omega, h2, h1⟩
  | succ n ih =>
    intro B hB h1 h2 h3
    by_cases hab : a ≤ B.card
    · exact ⟨B, hB, hab, h2, h1⟩
    · have hrem : D ≤ (T \ B).card := by
        rw [Finset.card_sdiff_of_subset hB]; omega
      obtain ⟨I₀, hI₀sub, hI₀card⟩ := Finset.exists_subset_card_eq hrem
      obtain ⟨I, hIne, hIprod⟩ := hzs D le_rfl (fun i => g (I₀.orderEmbOfFin hI₀card i))
      set I' : Finset ℕ := I.map (I₀.orderEmbOfFin hI₀card).toEmbedding with hI'
      have hI'sub : I' ⊆ T \ B := by
        intro p hp
        rw [hI', Finset.mem_map] at hp
        obtain ⟨i, _, rfl⟩ := hp
        exact hI₀sub (Finset.orderEmbOfFin_mem _ _ _)
      have hI'card : I'.card = I.card := by rw [hI', Finset.card_map]
      have hIle : I.card ≤ D := by
        have := Finset.card_le_univ I
        simpa using this
      have hIpos : 0 < I.card := hIne.card_pos
      have hI'prod : ∏ p ∈ I', g p = 1 := by
        rw [hI', Finset.prod_map]; simpa using hIprod
      have hdisj : Disjoint B I' := by
        rw [Finset.disjoint_left]
        intro p hpB hpI
        have := hI'sub hpI
        rw [Finset.mem_sdiff] at this
        exact this.2 hpB
      refine ih (B ∪ I') ?_ ?_ ?_ ?_
      · exact Finset.union_subset hB (hI'sub.trans Finset.sdiff_subset)
      · rw [Finset.prod_union hdisj, h1, hI'prod, one_mul]
      · rw [Finset.card_union_of_disjoint hdisj, hI'card]; omega
      · rw [Finset.card_union_of_disjoint hdisj, hI'card]; omega

end P246zZS

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246z_zero_sum_piece {Γ : Type} [CommGroup Γ] (D : ℕ)
    (hzs : ∀ n : ℕ, D ≤ n → ∀ s : Fin n → Γ, ∃ I : Finset (Fin n), I.Nonempty ∧ ∏ i ∈ I, s i = 1)
    (g : ℕ → Γ) (J a : ℕ) (hJ : a + D ≤ J) (C : Finset ℕ) :
    ∃ Bf : Finset ℕ → Finset ℕ, ∀ T ∈ C.powersetCard J,
      Bf T ⊆ T ∧ a ≤ (Bf T).card ∧ (Bf T).card < a + D ∧ ∏ p ∈ Bf T, g p = 1 := by
  classical
  have hD : 0 < D := by
    by_contra h
    have h0 : D = 0 := by omega
    subst h0
    obtain ⟨I, hI, _⟩ := hzs 0 le_rfl (fun i => 1)
    obtain ⟨i, _⟩ := hI
    exact i.elim0
  have key : ∀ T ∈ C.powersetCard J, ∃ B : Finset ℕ, B ⊆ T ∧ a ≤ B.card ∧ B.card < a + D ∧ ∏ p ∈ B, g p = 1 := by
    intro T hT
    rw [Finset.mem_powersetCard] at hT
    exact P246zZS.exists_piece D hzs g a T (by rw [hT.2]; exact hJ) a ∅ (Finset.empty_subset _)
      (by simp) (by simp; omega) (by simp)
  refine ⟨fun T => if h : T ∈ C.powersetCard J then Classical.choose (key T h) else ∅, ?_⟩
  intro T hT
  simp only [hT, dif_pos]
  exact Classical.choose_spec (key T hT)
