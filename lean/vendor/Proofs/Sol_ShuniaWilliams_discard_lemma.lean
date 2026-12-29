/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ShuniaWilliams.discard_lemma`, Prove2Me theorem 0a2c2c62-7e3d-5bda-882f-00a45f162e4e
  https://prove2.me/theorems/0a2c2c62-7e3d-5bda-882f-00a45f162e4e
Submission 39a94c5a-6409-422e-be24-626001610304 by vincentmele,
  submitted 2026-12-21 12:56 UTC, accepted 2026-12-21 12:57 UTC.
Statement by vincentmele, published 2026-12-21 12:25 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-21 12:57 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ShuniaWilliams_discard_lemma`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams

namespace DiscardLemma

private theorem exists_block {G : Type*} [CommGroup G] [Finite G] (D : Subgroup G) (l : List G)
    (hl : D.index ≤ l.length) :
    ∃ a b c : List G, l = a ++ b ++ c ∧ b ≠ [] ∧ b.prod ∈ D := by
  classical
  haveI : Fintype (G ⧸ D) := Fintype.ofFinite _
  have hcard : Fintype.card (G ⧸ D) = D.index := by
    rw [Subgroup.index, Nat.card_eq_fintype_card]
  let f : Fin (D.index + 1) → G ⧸ D := fun i => QuotientGroup.mk (l.take i).prod
  have hlt : Fintype.card (G ⧸ D) < Fintype.card (Fin (D.index + 1)) := by
    simp [hcard]
  obtain ⟨x, y, hxy, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  have key : ∀ i j : Fin (D.index + 1), i < j → f i = f j →
      ∃ a b c : List G, l = a ++ b ++ c ∧ b ≠ [] ∧ b.prod ∈ D := by
    intro i j hij hfij
    have hij' : (i : ℕ) < j := hij
    have hjl : (j : ℕ) ≤ l.length := by
      have := j.isLt; omega
    refine ⟨l.take i, (l.take j).drop i, l.drop j, ?_, ?_, ?_⟩
    · have h1 : l.take i = (l.take j).take i := by
        rw [List.take_take]; congr 1; omega
      conv_lhs => rw [← List.take_append_drop j l, ← List.take_append_drop i (l.take j), ← h1]
    · intro h
      have := congrArg List.length h
      simp at this
      omega
    · have h1 : l.take i = (l.take j).take i := by
        rw [List.take_take]; congr 1; omega
      have h2 : (l.take j).prod = (l.take i).prod * ((l.take j).drop i).prod := by
        conv_lhs => rw [← List.take_append_drop i (l.take j), ← h1]
        rw [List.prod_append]
      have h3 : (QuotientGroup.mk (l.take j).prod : G ⧸ D) = QuotientGroup.mk (l.take i).prod := hfij.symm
      rw [h2, QuotientGroup.mk_mul] at h3
      have h4 : (QuotientGroup.mk ((l.take j).drop i).prod : G ⧸ D) = 1 := by
        have := congrArg (fun z => (QuotientGroup.mk (l.take i).prod : G ⧸ D)⁻¹ * z) h3
        simpa using this
      exact (QuotientGroup.eq_one_iff _).mp h4
  rcases lt_or_gt_of_ne hxy with h | h
  · exact key x y h hf
  · exact key y x h hf.symm

private theorem main {G : Type*} [CommGroup G] [Finite G] (D : Subgroup G) :
    ∀ n : ℕ, ∀ l : List G, l.length = n →
    ∃ l' : List G, List.Subperm l' l ∧ l.length < l'.length + D.index ∧ l'.prod ∈ D := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hn
    by_cases hl : l.length < D.index
    · exact ⟨[], List.nil_subperm, by simpa using hl, by simp⟩
    · push_neg at hl
      obtain ⟨a, b, c, rfl, hb, hbD⟩ := exists_block D l hl
      have hlen : (a ++ c).length < n := by
        rw [← hn]
        have : 0 < b.length := List.length_pos_iff.mpr hb
        simp; omega
      obtain ⟨r', hr', hlen', hprod⟩ := ih _ hlen (a ++ c) rfl
      refine ⟨b ++ r', ?_, ?_, ?_⟩
      · have h1 : List.Subperm (b ++ r') (b ++ (a ++ c)) := (List.subperm_append_left b).mpr hr'
        refine h1.trans ?_
        refine List.Perm.subperm ?_
        rw [← List.append_assoc]
        exact List.Perm.append_right c List.perm_append_comm
      · simp at hlen' ⊢; omega
      · rw [List.prod_append]; exact D.mul_mem hbD hprod

end DiscardLemma

theorem _root_.P2MRelease.sol_ShuniaWilliams_discard_lemma {G : Type*} [CommGroup G] [Finite G] (D : Subgroup G) (l : List G) :
    ∃ l' : List G, l'.Sublist l ∧ l.length < l'.length + D.index ∧ l'.prod ∈ D := by
  obtain ⟨l1, h1, h2, h3⟩ := DiscardLemma.main D _ l rfl
  obtain ⟨l2, hp, hs⟩ := h1
  refine ⟨l2, hs, ?_, ?_⟩
  · rw [hp.length_eq]; exact h2
  · rw [hp.prod_eq]; exact h3
