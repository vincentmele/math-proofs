/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.p244f_select_avoid`, Prove2Me theorem 04184818-8653-5f86-bfb3-35acdb24d9bc
  https://prove2.me/theorems/04184818-8653-5f86-bfb3-35acdb24d9bc
Submission b14b4a72-4e3d-4bac-9787-d0dbc4d49e3b by vincentmele,
  submitted 2026-12-27 13:16 UTC, accepted 2026-12-27 13:18 UTC.
Statement by vincentmele, published 2026-12-27 13:00 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 13:18 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_p244f_select_avoid`;
  6 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
open Real Filter
open scoped Topology

namespace GP2aLowerHalf

private lemma p244f_cover3 (s : Finset ℕ) (h : s.card ≤ 3) : ∃ a b c : ℕ, s ⊆ {a, b, c} := by
  have h' : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by omega
  rcases h' with h0 | h1 | h2 | h3
  · rw [Finset.card_eq_zero] at h0
    exact ⟨0, 0, 0, by simp [h0]⟩
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
    exact ⟨a, a, a, by simp [ha]⟩
  · obtain ⟨a, b, -, hab⟩ := Finset.card_eq_two.mp h2
    exact ⟨a, b, b, by
      intro x hx; rw [hab] at hx; simp at hx ⊢; tauto⟩
  · obtain ⟨a, b, c, -, -, -, hab⟩ := Finset.card_eq_three.mp h3
    exact ⟨a, b, c, by rw [hab]⟩

private lemma p244f_pair {k : ℕ} (Qs : Finset ℕ) (i j : Fin k) (hij : i ≠ j) (φ : ℕ → ℕ) :
    ((Fintype.piFinset (fun _ : Fin k => Qs)).filter (fun t => t i = φ (t j))).card ≤
      Qs.card ^ (k - 1) := by
  classical
  have hcardU : (Fintype.piFinset (fun _ : {l : Fin k // l ≠ i} => Qs)).card = Qs.card ^ (k - 1) := by
    simp [Fintype.card_piFinset, Fintype.card_subtype_compl]
  rw [← hcardU]
  refine Finset.card_le_card_of_injOn (fun t => fun l : {l : Fin k // l ≠ i} => t l.1) ?_ ?_
  · intro t ht
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Fintype.mem_piFinset] at ht
    simp only [Finset.mem_coe, Fintype.mem_piFinset]
    intro l
    exact ht.1 _
  · intro t ht t' ht' htt
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at ht ht'
    have hj : t j = t' j := congrFun htt ⟨j, hij.symm⟩
    funext l
    by_cases hl : l = i
    · subst hl
      rw [ht.2, ht'.2, hj]
    · exact congrFun htt ⟨l, hl⟩

private lemma p244f_pairs_card (k : ℕ) :
    2 * ((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 < p.2)).card ≤ k ^ 2 := by
  set P := (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 < p.2) with hP
  set P' := (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.2 < p.1) with hP'
  have h1 : P.card = P'.card := by
    refine Finset.card_equiv (Equiv.prodComm _ _) ?_
    intro p
    simp [hP, hP']
  have hdisj : Disjoint P P' := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    simp only [hP, hP', Finset.mem_filter] at hp hp'
    exact absurd hp.2 (not_lt.mpr hp'.2.le)
  have h2 : (P ∪ P').card = P.card + P'.card := Finset.card_union_of_disjoint hdisj
  have h3 : (P ∪ P').card ≤ k ^ 2 := by
    calc (P ∪ P').card ≤ (Finset.univ : Finset (Fin k × Fin k)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = k ^ 2 := by simp [pow_two]
  omega

private lemma p244f_fs_count {k : ℕ} (Qs Fs : Finset ℕ) (i : Fin k) :
    ((Fintype.piFinset (fun _ : Fin k => Qs)).filter (fun t => t i ∈ Fs)).card ≤
      Fs.card * Qs.card ^ (k - 1) := by
  classical
  have hcardU : (Fs ×ˢ Fintype.piFinset (fun _ : {l : Fin k // l ≠ i} => Qs)).card =
      Fs.card * Qs.card ^ (k - 1) := by
    rw [Finset.card_product]
    simp [Fintype.card_piFinset, Fintype.card_subtype_compl]
  rw [← hcardU]
  refine Finset.card_le_card_of_injOn (fun t => (t i, fun l : {l : Fin k // l ≠ i} => t l.1)) ?_ ?_
  · intro t ht
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Fintype.mem_piFinset] at ht
    simp only [Finset.mem_coe, Finset.mem_product, Fintype.mem_piFinset]
    exact ⟨ht.2, fun l => ht.1 _⟩
  · intro t ht t' ht' htt
    simp only [Prod.mk.injEq] at htt
    funext l
    by_cases hl : l = i
    · subst hl; exact htt.1
    · exact congrFun htt.2 ⟨l, hl⟩

private theorem p244f_agt_main (k : ℕ) (hk : 1 ≤ k) (Qs Fs : Finset ℕ) (rel : ℕ → ℕ → Prop)
    (hsymm : ∀ q ∈ Qs, ∀ q' ∈ Qs, rel q q' → rel q' q)
    (hdeg : ∀ q ∈ Qs, ∃ s : Finset ℕ, s.card ≤ 2 ∧ ∀ q' ∈ Qs, q' ≠ q → rel q q' → q' ∈ s)
    (hn : 9 * (k : ℝ) ^ 2 + 6 * k * Fs.card ≤ 2 * Qs.card)
    (F : (Fin k → ℕ) → ℝ) (hF0 : ∀ t : Fin k → ℕ, (∀ i, t i ∈ Qs) → 0 ≤ F t)
    (M : ℝ) (hM : 0 ≤ M)
    (hsum : ∑ t ∈ Fintype.piFinset (fun _ : Fin k => Qs), F t ≤
      M * ((0.71 : ℝ) ^ k * (Qs.card : ℝ) ^ k)) :
    ∃ qs : Fin k → ℕ, Function.Injective qs ∧ (∀ j, qs j ∈ Qs ∧ qs j ∉ Fs) ∧
      (∀ i j, i ≠ j → ¬ rel (qs i) (qs j)) ∧ F qs ≤ 3 / 2 * M * (0.71 : ℝ) ^ k := by
  classical
  set n : ℕ := Qs.card with hn_def
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hFs0 : (0 : ℝ) ≤ 6 * k * Fs.card := by positivity
  have hnR : (0 : ℝ) < n := by linarith
  set T : Finset (Fin k → ℕ) := Fintype.piFinset (fun _ : Fin k => Qs) with hT
  have hTcard : T.card = n ^ k := by simp [hT, Fintype.card_piFinset, hn_def]
  have hTcardR : (T.card : ℝ) = (n : ℝ) ^ k := by rw [hTcard]; push_cast; rfl
  have hmemT : ∀ t, t ∈ T ↔ ∀ i, t i ∈ Qs := fun t => by simp [hT, Fintype.mem_piFinset]
  -- the relation
  choose! sR hsR1 hsR2 using hdeg
  set R : ℕ → Finset ℕ := fun q => if q ∈ Qs then insert q (sR q) else ∅ with hR
  have hRcard : ∀ q, (R q).card ≤ 3 := by
    intro q
    simp only [hR]
    split_ifs with hq
    · exact (Finset.card_insert_le _ _).trans (by have := hsR1 q hq; omega)
    · simp
  choose e₀ e₁ e₂ he using fun q => p244f_cover3 (R q) (hRcard q)
  set Bd : (Fin k → ℕ) → Fin k → Fin k → Prop :=
    fun t i j => t i = t j ∨ rel (t i) (t j) ∨ rel (t j) (t i) with hBd
  have hBdsymm : ∀ t i j, Bd t i j → Bd t j i := by
    intro t i j h
    simp only [hBd] at h ⊢
    rcases h with h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  have hpair2 : ∀ i j : Fin k, i ≠ j →
      ((T.filter (fun t => Bd t i j)).card : ℝ) * n ≤ 3 * (n : ℝ) ^ k := by
    intro i j hij
    have hsub : T.filter (fun t => Bd t i j) ⊆
        T.filter (fun t => t i = e₀ (t j)) ∪ T.filter (fun t => t i = e₁ (t j)) ∪
          T.filter (fun t => t i = e₂ (t j)) := by
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_union] at ht ⊢
      obtain ⟨htT, hb⟩ := ht
      have hti : t i ∈ Qs := (hmemT t).1 htT i
      have htj : t j ∈ Qs := (hmemT t).1 htT j
      have hmem : t i ∈ R (t j) := by
        simp only [hR, if_pos htj, Finset.mem_insert]
        by_cases heq : t i = t j
        · exact Or.inl heq
        · right
          refine hsR2 (t j) htj (t i) hti heq ?_
          simp only [hBd] at hb
          rcases hb with h | h | h
          · exact absurd h heq
          · exact hsymm _ hti _ htj h
          · exact h
      have := he (t j) hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h | h
      · exact Or.inl (Or.inl ⟨htT, h⟩)
      · exact Or.inl (Or.inr ⟨htT, h⟩)
      · exact Or.inr ⟨htT, h⟩
    have h2 : (T.filter (fun t => t i = e₀ (t j))).card ≤ n ^ (k - 1) := p244f_pair Qs i j hij e₀
    have h3 : (T.filter (fun t => t i = e₁ (t j))).card ≤ n ^ (k - 1) := p244f_pair Qs i j hij e₁
    have h4 : (T.filter (fun t => t i = e₂ (t j))).card ≤ n ^ (k - 1) := p244f_pair Qs i j hij e₂
    have h5 : (T.filter (fun t => Bd t i j)).card ≤ 3 * n ^ (k - 1) := by
      have := Finset.card_le_card hsub
      have h6 := Finset.card_union_le (T.filter (fun t => t i = e₀ (t j)) ∪ T.filter (fun t => t i = e₁ (t j)))
        (T.filter (fun t => t i = e₂ (t j)))
      have h7 := Finset.card_union_le (T.filter (fun t => t i = e₀ (t j))) (T.filter (fun t => t i = e₁ (t j)))
      omega
    have h8 : n ^ (k - 1) * n = n ^ k := by
      rw [← pow_succ]; congr 1; omega
    have h9 : ((T.filter (fun t => Bd t i j)).card : ℝ) ≤ 3 * (n : ℝ) ^ (k - 1) := by
      exact_mod_cast h5
    have h10 : ((n : ℝ) ^ (k - 1)) * n = (n : ℝ) ^ k := by exact_mod_cast h8
    calc _ ≤ 3 * (n : ℝ) ^ (k - 1) * n := by gcongr
      _ = _ := by rw [mul_assoc, h10]
  set pairs : Finset (Fin k × Fin k) := (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 < p.2)
    with hpairs
  set B2 : Finset (Fin k → ℕ) := T.filter (fun t => ∃ i j, i < j ∧ Bd t i j) with hB2
  have hB2sub : B2 ⊆ pairs.biUnion (fun p => T.filter (fun t => Bd t p.1 p.2)) := by
    intro t ht
    simp only [hB2, Finset.mem_filter] at ht
    obtain ⟨htT, i, j, hij, hb⟩ := ht
    simp only [Finset.mem_biUnion, hpairs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(i, j), hij, htT, hb⟩
  have hB2card : (B2.card : ℝ) * n ≤ pairs.card * (3 * (n : ℝ) ^ k) := by
    have h1 : B2.card ≤ ∑ p ∈ pairs, (T.filter (fun t => Bd t p.1 p.2)).card :=
      (Finset.card_le_card hB2sub).trans Finset.card_biUnion_le
    have h2 : (B2.card : ℝ) ≤ ∑ p ∈ pairs, ((T.filter (fun t => Bd t p.1 p.2)).card : ℝ) := by
      exact_mod_cast h1
    have h3 : (B2.card : ℝ) * n ≤ ∑ p ∈ pairs, ((T.filter (fun t => Bd t p.1 p.2)).card : ℝ) * n := by
      rw [← Finset.sum_mul]; gcongr
    refine h3.trans ?_
    calc _ ≤ ∑ p ∈ pairs, 3 * (n : ℝ) ^ k := by
          refine Finset.sum_le_sum (fun p hp => hpair2 p.1 p.2 ?_)
          simp only [hpairs, Finset.mem_filter] at hp
          exact hp.2.ne
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hpc : 2 * (pairs.card : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast p244f_pairs_card k
  have hnk : (0 : ℝ) < (n : ℝ) ^ k := by positivity
  have hB2le : (B2.card : ℝ) * (2 * n) ≤ (k : ℝ) ^ 2 * 3 * (n : ℝ) ^ k := by
    nlinarith [hB2card, hpc, hnk]
  -- tuples with an entry in Fs
  set B3 : Finset (Fin k → ℕ) := T.filter (fun t => ∃ i, t i ∈ Fs) with hB3
  have hB3sub : B3 ⊆ (Finset.univ : Finset (Fin k)).biUnion (fun i => T.filter (fun t => t i ∈ Fs)) := by
    intro t ht
    simp only [hB3, Finset.mem_filter] at ht
    obtain ⟨htT, i, hi⟩ := ht
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨i, htT, hi⟩
  have hB3card : (B3.card : ℝ) * n ≤ k * Fs.card * (n : ℝ) ^ k := by
    have h1 : B3.card ≤ ∑ i : Fin k, (T.filter (fun t => t i ∈ Fs)).card :=
      (Finset.card_le_card hB3sub).trans Finset.card_biUnion_le
    have h2 : ∀ i : Fin k, (T.filter (fun t => t i ∈ Fs)).card ≤ Fs.card * n ^ (k - 1) :=
      fun i => p244f_fs_count Qs Fs i
    have h3 : B3.card ≤ k * (Fs.card * n ^ (k - 1)) := by
      refine h1.trans ?_
      calc ∑ i : Fin k, (T.filter (fun t => t i ∈ Fs)).card ≤ ∑ _i : Fin k, Fs.card * n ^ (k - 1) :=
            Finset.sum_le_sum (fun i _ => h2 i)
        _ = k * (Fs.card * n ^ (k - 1)) := by simp
    have h8 : n ^ (k - 1) * n = n ^ k := by
      rw [← pow_succ]; congr 1; omega
    have h10 : ((n : ℝ) ^ (k - 1)) * n = (n : ℝ) ^ k := by exact_mod_cast h8
    have h4 : (B3.card : ℝ) ≤ k * (Fs.card * (n : ℝ) ^ (k - 1)) := by exact_mod_cast h3
    calc (B3.card : ℝ) * n ≤ k * (Fs.card * (n : ℝ) ^ (k - 1)) * n := by gcongr
      _ = k * Fs.card * ((n : ℝ) ^ (k - 1) * n) := by ring
      _ = _ := by rw [h10]
  set Bad : Finset (Fin k → ℕ) := B2 ∪ B3 with hBad
  have hBadle : (Bad.card : ℝ) ≤ (n : ℝ) ^ k / 3 := by
    have hu : Bad.card ≤ B2.card + B3.card := Finset.card_union_le _ _
    have hu' : (Bad.card : ℝ) ≤ B2.card + B3.card := by exact_mod_cast hu
    have hFs0 : (0 : ℝ) ≤ Fs.card := Nat.cast_nonneg _
    have h1 : ((B2.card : ℝ) + B3.card) * (2 * n) ≤ (3 * (k : ℝ) ^ 2 + 2 * k * Fs.card) * (n : ℝ) ^ k := by
      nlinarith [hB2le, hB3card]
    have h2 : (3 * (k : ℝ) ^ 2 + 2 * k * Fs.card) ≤ (2 / 3) * n := by linarith
    have h3 : ((B2.card : ℝ) + B3.card) * (2 * n) ≤ (2 / 3 * n) * (n : ℝ) ^ k := by
      refine h1.trans ?_
      exact mul_le_mul_of_nonneg_right h2 hnk.le
    have h4 : ((B2.card : ℝ) + B3.card) * 3 ≤ (n : ℝ) ^ k := by
      have : ((B2.card : ℝ) + B3.card) * 3 * (n * 2 / 3) ≤ (n : ℝ) ^ k * (n * 2 / 3) := by nlinarith
      exact le_of_mul_le_mul_right this (by positivity)
    linarith
  -- good tuples
  have hB2T : Bad ⊆ T := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  set Good : Finset (Fin k → ℕ) := T \ Bad with hGood
  have hGcard : (Good.card : ℝ) + Bad.card = (n : ℝ) ^ k := by
    have h2 : Good.card + Bad.card = T.card := Finset.card_sdiff_add_card_eq_card hB2T
    rw [← hTcardR]; exact_mod_cast h2
  have hGlow : (2 / 3 : ℝ) * (n : ℝ) ^ k ≤ Good.card := by linarith
  have hGpos : 0 < Good.card := by
    have hnk : (0 : ℝ) < (n : ℝ) ^ k := by positivity
    have : (0 : ℝ) < Good.card := by linarith
    exact_mod_cast this
  set c : ℝ := 3 / 2 * M * (0.71 : ℝ) ^ k with hc
  have hc0 : 0 ≤ c := by positivity
  have hex : ∃ t ∈ Good, F t ≤ c := by
    by_contra hcon
    push Not at hcon
    have hne : Good.Nonempty := Finset.card_pos.mp hGpos
    have h1 : ∑ t ∈ Good, c < ∑ t ∈ Good, F t := Finset.sum_lt_sum_of_nonempty hne hcon
    have h2 : ∑ t ∈ Good, F t ≤ ∑ t ∈ T, F t :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun t ht _ => hF0 t ((hmemT t).1 ht))
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h3 : (n : ℝ) ^ k * (M * (0.71 : ℝ) ^ k) ≤ Good.card * c := by
      calc (n : ℝ) ^ k * (M * (0.71 : ℝ) ^ k) = ((2 / 3 : ℝ) * (n : ℝ) ^ k) * c := by
            simp only [hc]; ring
        _ ≤ Good.card * c := mul_le_mul_of_nonneg_right hGlow hc0
    nlinarith [hsum]
  obtain ⟨t, htG, hSt⟩ := hex
  have htT : t ∈ T := (Finset.mem_sdiff.1 htG).1
  have htB : t ∉ Bad := (Finset.mem_sdiff.1 htG).2
  have htnb : ¬ ∃ i j, i < j ∧ Bd t i j := fun h =>
    htB (Finset.mem_union_left _ (by simp only [hB2, Finset.mem_filter]; exact ⟨htT, h⟩))
  have htnF : ∀ i, t i ∉ Fs := fun i hi =>
    htB (Finset.mem_union_right _ (by simp only [hB3, Finset.mem_filter]; exact ⟨htT, i, hi⟩))
  have hgood : ∀ i j, i ≠ j → ¬ Bd t i j := by
    intro i j hij hb
    rcases lt_or_gt_of_ne hij with h | h
    · exact htnb ⟨i, j, h, hb⟩
    · exact htnb ⟨j, i, h, hBdsymm t i j hb⟩
  refine ⟨t, ?_, fun j => ⟨(hmemT t).1 htT j, htnF j⟩, ?_, hSt⟩
  · intro i j hij
    by_contra hne
    exact hgood i j hne (Or.inl hij)
  · intro i j hij hr
    exact hgood i j hij (Or.inr (Or.inl hr))

private theorem p244f_ws_main {ι : Type*} (k : ℕ) (hk : 1 ≤ k) (Qs Fs : Finset ℕ) (rel : ℕ → ℕ → Prop)
    (hsymm : ∀ q ∈ Qs, ∀ q' ∈ Qs, rel q q' → rel q' q)
    (hdeg : ∀ q ∈ Qs, ∃ s : Finset ℕ, s.card ≤ 2 ∧ ∀ q' ∈ Qs, q' ≠ q → rel q q' → q' ∈ s)
    (hn : 9 * (k : ℝ) ^ 2 + 6 * k * Fs.card ≤ 2 * Qs.card)
    (Xs : Finset ι) (w : ι → ℝ → ℝ) (g : ι → ℝ → ℕ → ℝ)
    (hw : ∀ x ∈ Xs, ContinuousOn (w x) (Set.Icc 0 1) ∧ ∀ θ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w x θ)
    (hgc : ∀ x ∈ Xs, ∀ q : ℕ, ContinuousOn (fun θ : ℝ => g x θ q) (Set.Icc 0 1))
    (hg0 : ∀ x θ q, 0 ≤ g x θ q)
    (hmean : ∀ x ∈ Xs, ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∑ q ∈ Qs, g x θ q ≤ 0.71 * Qs.card) :
    ∃ qs : Fin k → ℕ, Function.Injective qs ∧ (∀ j, qs j ∈ Qs ∧ qs j ∉ Fs) ∧
      (∀ i j, i ≠ j → ¬ rel (qs i) (qs j)) ∧
      ∑ x ∈ Xs, (∫ θ in (0 : ℝ)..1, w x θ * ∏ j, g x θ (qs j)) ≤
        3 / 2 * (0.71 : ℝ) ^ k * ∑ x ∈ Xs, (∫ θ in (0 : ℝ)..1, w x θ) := by
  classical
  set T : Finset (Fin k → ℕ) := Fintype.piFinset (fun _ : Fin k => Qs) with hT
  set M : ℝ := ∑ x ∈ Xs, (∫ θ in (0 : ℝ)..1, w x θ) with hMdef
  have hIcc : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
  have hint : ∀ {f : ℝ → ℝ}, ContinuousOn f (Set.Icc 0 1) → IntervalIntegrable f MeasureTheory.volume 0 1 :=
    fun hf => hf.intervalIntegrable_of_Icc zero_le_one
  have hprodc : ∀ x ∈ Xs, ∀ t : Fin k → ℕ,
      ContinuousOn (fun θ : ℝ => w x θ * ∏ i, g x θ (t i)) (Set.Icc 0 1) := fun x hx t =>
    (hw x hx).1.mul (continuousOn_finsetProd _ (fun i _ => hgc x hx (t i)))
  have hF0 : ∀ t : Fin k → ℕ, (∀ i, t i ∈ Qs) →
      0 ≤ ∑ x ∈ Xs, (∫ θ in (0 : ℝ)..1, w x θ * ∏ i, g x θ (t i)) := by
    intro t _
    refine Finset.sum_nonneg (fun x hx => ?_)
    exact intervalIntegral.integral_nonneg zero_le_one
      (fun θ hθ => mul_nonneg ((hw x hx).2 θ hθ) (Finset.prod_nonneg (fun i _ => hg0 _ _ _)))
  have hM : 0 ≤ M :=
    Finset.sum_nonneg (fun x hx => intervalIntegral.integral_nonneg zero_le_one (fun θ hθ => (hw x hx).2 θ hθ))
  have hsum : ∑ t ∈ T, (∑ x ∈ Xs, (∫ θ in (0 : ℝ)..1, w x θ * ∏ i, g x θ (t i))) ≤
      M * ((0.71 : ℝ) ^ k * (Qs.card : ℝ) ^ k) := by
    rw [Finset.sum_comm, hMdef, Finset.sum_mul]
    refine Finset.sum_le_sum (fun x hx => ?_)
    have hfs := intervalIntegral.integral_finsetSum (s := T)
      (f := fun t θ => w x θ * ∏ i, g x θ (t i)) (a := 0) (b := 1) (μ := MeasureTheory.volume)
      (fun t _ => hint (hprodc x hx t))
    rw [← hfs]
    have hpt : ∀ θ : ℝ, ∑ t ∈ T, w x θ * ∏ i, g x θ (t i) = w x θ * (∑ q ∈ Qs, g x θ q) ^ k := by
      intro θ
      rw [← Finset.mul_sum, ← Fin.prod_const k (∑ q ∈ Qs, g x θ q)]
      congr 1
      exact (Finset.prod_univ_sum (fun _ : Fin k => Qs) (fun _ q => g x θ q)).symm
    simp only [hpt]
    have hc : ∫ θ in (0 : ℝ)..1, w x θ * ((0.71 : ℝ) ^ k * (Qs.card : ℝ) ^ k) =
        (∫ θ in (0 : ℝ)..1, w x θ) * ((0.71 : ℝ) ^ k * (Qs.card : ℝ) ^ k) :=
      intervalIntegral.integral_mul_const _ _
    rw [← hc]
    refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ ?_
    · exact hint ((hw x hx).1.mul
        ((continuousOn_finsetSum _ (fun q _ => hgc x hx q)).pow k))
    · exact hint ((hw x hx).1.mul continuousOn_const)
    · intro θ hθ
      have h1 : (∑ q ∈ Qs, g x θ q) ^ k ≤ (0.71 : ℝ) ^ k * (Qs.card : ℝ) ^ k := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (Finset.sum_nonneg (fun q _ => hg0 _ _ _)) (hmean x hx θ hθ) k
      exact mul_le_mul_of_nonneg_left h1 ((hw x hx).2 θ hθ)
  obtain ⟨qs, hinj, hmem, hrel, hbd⟩ := p244f_agt_main k hk Qs Fs rel hsymm hdeg hn
    (fun t => ∑ x ∈ Xs, (∫ θ in (0 : ℝ)..1, w x θ * ∏ i, g x θ (t i))) hF0 M hM hsum
  refine ⟨qs, hinj, hmem, hrel, ?_⟩
  calc _ ≤ 3 / 2 * M * (0.71 : ℝ) ^ k := hbd
    _ = _ := by rw [hMdef]; ring

end GP2aLowerHalf

theorem _root_.P2MRelease.sol_GP2aLowerHalf_p244f_select_avoid {ι : Type*} (k : ℕ) (hk : 1 ≤ k) (Qs Fs : Finset ℕ) (rel : ℕ → ℕ → Prop)
    (hsymm : ∀ q ∈ Qs, ∀ q' ∈ Qs, rel q q' → rel q' q)
    (hdeg : ∀ q ∈ Qs, ∃ s : Finset ℕ, s.card ≤ 2 ∧ ∀ q' ∈ Qs, q' ≠ q → rel q q' → q' ∈ s)
    (hn : 9 * (k : ℝ) ^ 2 + 6 * k * Fs.card ≤ 2 * Qs.card)
    (Xs : Finset ι) (w : ι → ℝ → ℝ) (g : ι → ℝ → ℕ → ℝ)
    (hw : ∀ x ∈ Xs, ContinuousOn (w x) (Set.Icc 0 1) ∧ ∀ θ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w x θ)
    (hgc : ∀ x ∈ Xs, ∀ q : ℕ, ContinuousOn (fun θ : ℝ => g x θ q) (Set.Icc 0 1))
    (hg0 : ∀ x θ q, 0 ≤ g x θ q)
    (hmean : ∀ x ∈ Xs, ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∑ q ∈ Qs, g x θ q ≤ 0.71 * Qs.card) :
    ∃ qs : Fin k → ℕ, Function.Injective qs ∧ (∀ j, qs j ∈ Qs ∧ qs j ∉ Fs) ∧
      (∀ i j, i ≠ j → ¬ rel (qs i) (qs j)) ∧
      ∑ x ∈ Xs, (∫ θ in (0 : ℝ)..1, w x θ * ∏ j, g x θ (qs j)) ≤
        3 / 2 * (0.71 : ℝ) ^ k * ∑ x ∈ Xs, (∫ θ in (0 : ℝ)..1, w x θ) :=
  GP2aLowerHalf.p244f_ws_main k hk Qs Fs rel hsymm hdeg hn Xs w g hw hgc hg0 hmean
