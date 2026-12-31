/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246z_greedy`, Prove2Me theorem 453d71ac-1ec3-547c-a1db-08a0ae6d2a0d
  https://prove2.me/theorems/453d71ac-1ec3-547c-a1db-08a0ae6d2a0d
Submission d3ab9cb2-5736-4790-8ed2-54f6d1c8c08b by vincentmele,
  submitted 2026-12-30 03:09 UTC, accepted 2026-12-30 03:11 UTC.
Statement by vincentmele, published 2026-12-30 03:09 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 03:11 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246z_greedy`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

/-!
Greedy choice of pairwise disjoint `J`-subsets with prescribed classes. Let `N = |C|`, `W = C(N, J)` and let `f` assign
a class to each `J`-subset of `C`. If each class `h` of the list `l` is taken by at least `θ` of the `J`-subsets, and a
forbidden set `U` (here `A` together with the sets chosen so far, at most `|A| + |l| J` points) kills at most
`|U| C(N-1, J-1) = |U| J W / N < θ` of them, then a `J`-subset of class `h` avoiding `U` exists. Choose the subsets one
by one, enlarging `U` by each chosen set (induction on `l`).
-/

open Finset

namespace P246zGreedy

/-- The number of `J`-subsets of `P` containing a fixed subset `Y ⊆ P` is at most `C(n - |Y|, J - |Y|)`. -/
private lemma card_supersets_le {ι : Type} [DecidableEq ι] (P Y : Finset ι) (hY : Y ⊆ P) (J : ℕ) (_hYJ : Y.card ≤ J) :
    ((P.powersetCard J).filter fun P₀ => Y ⊆ P₀).card ≤ (P.card - Y.card).choose (J - Y.card) := by
  have hmaps : ∀ P₀ ∈ (P.powersetCard J).filter (fun P₀ => Y ⊆ P₀),
      P₀ \ Y ∈ (P \ Y).powersetCard (J - Y.card) := by
    intro P₀ hP₀
    rw [mem_filter, mem_powersetCard] at hP₀
    rw [mem_powersetCard]
    refine ⟨sdiff_subset_sdiff hP₀.1.1 (le_refl _), ?_⟩
    rw [card_sdiff_of_subset hP₀.2, hP₀.1.2]
  have hinj : Set.InjOn (fun P₀ => P₀ \ Y) ((P.powersetCard J).filter (fun P₀ => Y ⊆ P₀) : Set (Finset ι)) := by
    intro A hA B hB hAB
    simp only [coe_filter, Set.mem_setOf_eq] at hA hB
    have hA2 : A = (A \ Y) ∪ Y := (sdiff_union_of_subset hA.2).symm
    have hB2 : B = (B \ Y) ∪ Y := (sdiff_union_of_subset hB.2).symm
    simp only at hAB
    rw [hA2, hB2, hAB]
  have := card_le_card_of_injOn (fun P₀ => P₀ \ Y) hmaps hinj
  rw [card_powersetCard, card_sdiff_of_subset hY] at this
  exact this

/-- The `J`-subsets of `C` meeting `A` number at most `|A| C(N-1, J-1)`, and `N C(N-1,J-1) = J C(N,J)`. -/
private lemma bad_count (C A : Finset ℕ) (J : ℕ) (hJ : 1 ≤ J) (hJN : J ≤ C.card) :
    ((((C.powersetCard J).filter fun T => ¬ Disjoint T A).card : ℕ) : ℝ) * C.card ≤
      (A.card : ℝ) * J * (C.card.choose J : ℝ) := by
  have hN : 1 ≤ C.card := le_trans hJ hJN
  have hsub : (C.powersetCard J).filter (fun T => ¬ Disjoint T A) ⊆
      (A ∩ C).biUnion (fun p => (C.powersetCard J).filter (fun T => {p} ⊆ T)) := by
    intro T hT
    rw [mem_filter, mem_powersetCard] at hT
    rw [Finset.not_disjoint_iff] at hT
    obtain ⟨hT1, p, hpT, hpA⟩ := hT
    rw [mem_biUnion]
    refine ⟨p, mem_inter.mpr ⟨hpA, hT1.1 hpT⟩, ?_⟩
    rw [mem_filter, mem_powersetCard]
    exact ⟨⟨hT1.1, hT1.2⟩, by simpa using hpT⟩
  have h1 : ((C.powersetCard J).filter (fun T => ¬ Disjoint T A)).card ≤
      (A ∩ C).card * (C.card - 1).choose (J - 1) := by
    refine (card_le_card hsub).trans ((card_biUnion_le).trans ?_)
    calc ∑ p ∈ A ∩ C, ((C.powersetCard J).filter (fun T => {p} ⊆ T)).card
        ≤ ∑ p ∈ A ∩ C, (C.card - 1).choose (J - 1) := by
          apply sum_le_sum
          intro p hp
          have := card_supersets_le C {p} (by simpa using (mem_inter.mp hp).2) J (by simpa using hJ)
          simpa using this
      _ = (A ∩ C).card * (C.card - 1).choose (J - 1) := by rw [sum_const, smul_eq_mul]
  have h2 : C.card * (C.card - 1).choose (J - 1) = J * C.card.choose J := by
    obtain ⟨n, hn⟩ : ∃ n, C.card = n + 1 := ⟨C.card - 1, by omega⟩
    obtain ⟨k, hk⟩ : ∃ k, J = k + 1 := ⟨J - 1, by omega⟩
    rw [hn, hk]
    simp only [Nat.add_sub_cancel]
    rw [Nat.add_one_mul_choose_eq]
    ring
  have h3 : (A ∩ C).card ≤ A.card := card_le_card inter_subset_left
  calc ((((C.powersetCard J).filter fun T => ¬ Disjoint T A).card : ℕ) : ℝ) * C.card
      ≤ (((A ∩ C).card * (C.card - 1).choose (J - 1) : ℕ) : ℝ) * C.card := by
        gcongr
    _ ≤ ((A.card * (C.card - 1).choose (J - 1) : ℕ) : ℝ) * C.card := by
        gcongr
    _ = (A.card : ℝ) * ((C.card * (C.card - 1).choose (J - 1) : ℕ) : ℝ) := by push_cast; ring
    _ = (A.card : ℝ) * J * (C.card.choose J : ℝ) := by
        rw [h2]; push_cast; ring

end P246zGreedy

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246z_greedy {γ : Type} [DecidableEq γ] (C : Finset ℕ) (J : ℕ) (hJN : J ≤ C.card) (f : Finset ℕ → γ)
    (θ : ℝ) (l : List γ) (A : Finset ℕ)
    (hl : ∀ h ∈ l, θ ≤ (((C.powersetCard J).filter (fun T => f T = h)).card : ℝ))
    (hθ : ((A.card + l.length * J : ℕ) : ℝ) * J * (C.card.choose J : ℝ) < θ * C.card) :
    ∃ T : Fin l.length → Finset ℕ, (∀ i, T i ∈ C.powersetCard J ∧ f (T i) = l.get i) ∧
      (∀ i i', i ≠ i' → Disjoint (T i) (T i')) ∧ (∀ i, Disjoint (T i) A) := by
  classical
  induction l generalizing A with
  | nil => exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | cons h l ih =>
    -- the first set
    have hex : ∃ T₀ ∈ C.powersetCard J, f T₀ = h ∧ Disjoint T₀ A := by
      by_contra hno
      push Not at hno
      have hsub : (C.powersetCard J).filter (fun T => f T = h) ⊆
          (C.powersetCard J).filter (fun T => ¬ Disjoint T A) := by
        intro T hT
        rw [mem_filter] at hT ⊢
        exact ⟨hT.1, fun hd => hno T hT.1 hT.2 hd⟩
      have hcard := card_le_card hsub
      have hθ1 := hl h (by simp)
      have hcardR : θ ≤ ((((C.powersetCard J).filter fun T => ¬ Disjoint T A).card : ℕ) : ℝ) :=
        hθ1.trans (by exact_mod_cast hcard)
      have hNpos : (0 : ℝ) < C.card := by
        by_contra hc
        have : (C.card : ℝ) = 0 := le_antisymm (not_lt.mp hc) (Nat.cast_nonneg _)
        rw [this] at hθ
        have h0 : (0 : ℝ) ≤ ((A.card + (h :: l).length * J : ℕ) : ℝ) * J * (C.card.choose J : ℝ) := by positivity
        linarith
      rcases Nat.eq_zero_or_pos J with hJ0 | hJ0
      · subst hJ0
        -- the only 0-subset is ∅, which is disjoint from A
        have hbad : ((C.powersetCard 0).filter fun T => ¬ Disjoint T A) = ∅ := by
          apply Finset.filter_eq_empty_iff.mpr
          intro T hT
          rw [mem_powersetCard, Finset.card_eq_zero] at hT
          rw [hT.2]; simp
        rw [hbad] at hcardR
        simp at hcardR
        -- θ ≤ 0 contradicts hθ
        have : ((A.card + (h :: l).length * 0 : ℕ) : ℝ) * (0 : ℕ) * (C.card.choose 0 : ℝ) = 0 := by simp
        rw [this] at hθ
        nlinarith
      · have hb := P246zGreedy.bad_count C A J hJ0 hJN
        have hlen : 1 ≤ (h :: l).length := by simp
        have h4 : (A.card : ℝ) * J * (C.card.choose J : ℝ) ≤
            ((A.card + (h :: l).length * J : ℕ) : ℝ) * J * (C.card.choose J : ℝ) := by
          have : (A.card : ℝ) ≤ ((A.card + (h :: l).length * J : ℕ) : ℝ) := by
            exact_mod_cast Nat.le_add_right _ _
          have h5 : (0 : ℝ) ≤ (J : ℝ) * (C.card.choose J : ℝ) := by positivity
          nlinarith
        have h6 : (((C.powersetCard J).filter fun T => ¬ Disjoint T A).card : ℝ) * C.card < θ * C.card := by
          linarith
        have := lt_of_mul_lt_mul_right h6 hNpos.le
        linarith
    obtain ⟨T₀, hT₀, hfT₀, hdisj⟩ := hex
    have hT₀card : T₀.card = J := (mem_powersetCard.mp hT₀).2
    -- the rest
    have hθ' : (((A ∪ T₀).card + l.length * J : ℕ) : ℝ) * J * (C.card.choose J : ℝ) < θ * C.card := by
      refine lt_of_le_of_lt ?_ hθ
      have hle : (A ∪ T₀).card + l.length * J ≤ A.card + (h :: l).length * J := by
        have := card_union_le A T₀
        simp only [List.length_cons]
        nlinarith
      have : (((A ∪ T₀).card + l.length * J : ℕ) : ℝ) ≤ ((A.card + (h :: l).length * J : ℕ) : ℝ) := by
        exact_mod_cast hle
      have h5 : (0 : ℝ) ≤ (J : ℝ) * (C.card.choose J : ℝ) := by positivity
      nlinarith
    obtain ⟨T', hT'1, hT'2, hT'3⟩ := ih (A ∪ T₀) (fun h' hh' => hl h' (List.mem_cons_of_mem _ hh')) hθ'
    refine ⟨Fin.cons T₀ T', ?_, ?_, ?_⟩
    · intro i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
      · simp only [Fin.cons_zero]
        exact ⟨hT₀, by simpa using hfT₀⟩
      · simp only [Fin.cons_succ]
        simpa using hT'1 i
    · intro i i' hii
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ i' with rfl | ⟨i', rfl⟩
      · exact absurd rfl hii
      · simp only [Fin.cons_zero, Fin.cons_succ]
        exact (disjoint_union_right.mp (hT'3 i')).2.symm
      · simp only [Fin.cons_zero, Fin.cons_succ]
        exact (disjoint_union_right.mp (hT'3 i)).2
      · simp only [Fin.cons_succ]
        exact hT'2 i i' (fun h => hii (by rw [h]))
    · intro i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
      · simpa using hdisj
      · simp only [Fin.cons_succ]
        exact (disjoint_union_right.mp (hT'3 i)).1
