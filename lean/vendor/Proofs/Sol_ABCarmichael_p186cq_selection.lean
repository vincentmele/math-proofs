/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichael.p186cq_selection`, Prove2Me theorem f5d230be-f909-5a3a-877f-64a89dd899c3
  https://prove2.me/theorems/f5d230be-f909-5a3a-877f-64a89dd899c3
Submission 5aad2676-3f62-4531-8ec5-0aa7ec0bf3bd by vincentmele,
  submitted 2026-12-23 05:19 UTC, accepted 2026-12-23 05:20 UTC.
Statement by vincentmele, published 2026-12-23 05:16 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 05:20 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichael_p186cq_selection`;
  4 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
open Real Filter
open scoped Topology

namespace ABCarmichael

private lemma p186_cover3 (s : Finset ℕ) (h : s.card ≤ 3) : ∃ a b c : ℕ, s ⊆ {a, b, c} := by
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

private lemma p186_pair {k : ℕ} (Qs : Finset ℕ) (i j : Fin k) (hij : i ≠ j) (φ : ℕ → ℕ) :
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

private lemma p186_pairs_card (k : ℕ) :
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

private theorem p186_selection {ι : Type*} (k : ℕ) (hk : 1 ≤ k) (Qs : Finset ℕ) (rel : ℕ → ℕ → Prop)
    (hsymm : ∀ q ∈ Qs, ∀ q' ∈ Qs, rel q q' → rel q' q)
    (hdeg : ∀ q ∈ Qs, ∃ s : Finset ℕ, s.card ≤ 2 ∧ ∀ q' ∈ Qs, q' ≠ q → rel q q' → q' ∈ s)
    (Xs : Finset ι) (g : ι → ℕ → ℝ) (hg0 : ∀ x q, 0 ≤ g x q)
    (hmean : ∀ x ∈ Xs, ∑ q ∈ Qs, g x q ≤ 0.71 * Qs.card)
    (hn : 9 * (k : ℝ) ^ 2 ≤ 2 * Qs.card)
    (K : ℝ) (hK : (Xs.card : ℝ) ≤ K) :
    ∃ qs : Fin k → ℕ, Function.Injective qs ∧ (∀ j, qs j ∈ Qs) ∧
      (∀ i j, i ≠ j → ¬ rel (qs i) (qs j)) ∧
      ∑ x ∈ Xs, ∏ j, g x (qs j) ≤ 3 / 2 * K * (0.71 : ℝ) ^ k := by
  classical
  set n : ℕ := Qs.card with hn_def
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hnR : (0 : ℝ) < n := by linarith
  set T : Finset (Fin k → ℕ) := Fintype.piFinset (fun _ : Fin k => Qs) with hT
  have hTcard : T.card = n ^ k := by simp [hT, Fintype.card_piFinset, hn_def]
  have hTcardR : (T.card : ℝ) = (n : ℝ) ^ k := by rw [hTcard]; push_cast; rfl
  have hmemT : ∀ t, t ∈ T ↔ ∀ i, t i ∈ Qs := fun t => by simp [hT, Fintype.mem_piFinset]
  set S : (Fin k → ℕ) → ℝ := fun t => ∑ x ∈ Xs, ∏ i, g x (t i) with hS
  have hS0 : ∀ t, 0 ≤ S t := fun t =>
    Finset.sum_nonneg (fun x _ => Finset.prod_nonneg (fun i _ => hg0 _ _))
  -- total sum
  have hsum : ∑ t ∈ T, S t ≤ K * ((0.71 : ℝ) ^ k * (n : ℝ) ^ k) := by
    have e : ∑ t ∈ T, S t = ∑ x ∈ Xs, (∑ q ∈ Qs, g x q) ^ k := by
      simp only [hS]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [← Fin.prod_const k (∑ q ∈ Qs, g x q)]
      exact (Finset.prod_univ_sum (fun _ : Fin k => Qs) (fun _ q => g x q)).symm
    rw [e]
    have h1 : ∀ x ∈ Xs, (∑ q ∈ Qs, g x q) ^ k ≤ (0.71 : ℝ) ^ k * (n : ℝ) ^ k := by
      intro x hx
      rw [← mul_pow]
      exact pow_le_pow_left₀ (Finset.sum_nonneg (fun q _ => hg0 _ _)) (hmean x hx) k
    calc ∑ x ∈ Xs, (∑ q ∈ Qs, g x q) ^ k ≤ ∑ x ∈ Xs, (0.71 : ℝ) ^ k * (n : ℝ) ^ k :=
          Finset.sum_le_sum h1
      _ = (Xs.card : ℝ) * ((0.71 : ℝ) ^ k * (n : ℝ) ^ k) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ K * ((0.71 : ℝ) ^ k * (n : ℝ) ^ k) := by
          gcongr
  -- the relation
  choose! sR hsR1 hsR2 using hdeg
  set R : ℕ → Finset ℕ := fun q => if q ∈ Qs then insert q (sR q) else ∅ with hR
  have hRcard : ∀ q, (R q).card ≤ 3 := by
    intro q
    simp only [hR]
    split_ifs with hq
    · exact (Finset.card_insert_le _ _).trans (by have := hsR1 q hq; omega)
    · simp
  choose e₀ e₁ e₂ he using fun q => p186_cover3 (R q) (hRcard q)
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
    have h2 : (T.filter (fun t => t i = e₀ (t j))).card ≤ n ^ (k - 1) := p186_pair Qs i j hij e₀
    have h3 : (T.filter (fun t => t i = e₁ (t j))).card ≤ n ^ (k - 1) := p186_pair Qs i j hij e₁
    have h4 : (T.filter (fun t => t i = e₂ (t j))).card ≤ n ^ (k - 1) := p186_pair Qs i j hij e₂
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
  have hpc : 2 * (pairs.card : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast p186_pairs_card k
  have hB2le : (B2.card : ℝ) ≤ (n : ℝ) ^ k / 3 := by
    have hnk : (0 : ℝ) < (n : ℝ) ^ k := by positivity
    have h1 : (B2.card : ℝ) * n * 2 ≤ (k : ℝ) ^ 2 * (3 * (n : ℝ) ^ k) := by
      nlinarith [hB2card, hpc, hnk]
    have h2 : (k : ℝ) ^ 2 * 3 ≤ (2 / 3) * n := by linarith
    have h3 : (B2.card : ℝ) * n * 2 ≤ (2 / 3 * n) * (n : ℝ) ^ k := by nlinarith
    have h4 : (B2.card : ℝ) * 3 ≤ (n : ℝ) ^ k := by
      have : (B2.card : ℝ) * 3 * (n * 2 / 3) ≤ (n : ℝ) ^ k * (n * 2 / 3) := by nlinarith
      exact le_of_mul_le_mul_right this (by positivity)
    linarith
  -- good tuples
  have hB2T : B2 ⊆ T := Finset.filter_subset _ _
  set Good : Finset (Fin k → ℕ) := T \ B2 with hGood
  have hGcard : (Good.card : ℝ) + B2.card = (n : ℝ) ^ k := by
    have h2 : Good.card + B2.card = T.card := Finset.card_sdiff_add_card_eq_card hB2T
    rw [← hTcardR]; exact_mod_cast h2
  have hGlow : (2 / 3 : ℝ) * (n : ℝ) ^ k ≤ Good.card := by linarith
  have hGpos : 0 < Good.card := by
    have hnk : (0 : ℝ) < (n : ℝ) ^ k := by positivity
    have : (0 : ℝ) < Good.card := by linarith
    exact_mod_cast this
  set c : ℝ := 3 / 2 * K * (0.71 : ℝ) ^ k with hc
  have hK0 : 0 ≤ K := (Nat.cast_nonneg _).trans hK
  have hc0 : 0 ≤ c := by positivity
  have hex : ∃ t ∈ Good, S t ≤ c := by
    by_contra hcon
    push Not at hcon
    have hne : Good.Nonempty := Finset.card_pos.mp hGpos
    have h1 : ∑ t ∈ Good, c < ∑ t ∈ Good, S t := Finset.sum_lt_sum_of_nonempty hne hcon
    have h2 : ∑ t ∈ Good, S t ≤ ∑ t ∈ T, S t :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun t _ _ => hS0 t)
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h3 : (n : ℝ) ^ k * (K * (0.71 : ℝ) ^ k) ≤ Good.card * c := by
      calc (n : ℝ) ^ k * (K * (0.71 : ℝ) ^ k) = ((2 / 3 : ℝ) * (n : ℝ) ^ k) * c := by
            simp only [hc]; ring
        _ ≤ Good.card * c := mul_le_mul_of_nonneg_right hGlow hc0
    nlinarith [hsum]
  obtain ⟨t, htG, hSt⟩ := hex
  simp only [hGood, Finset.mem_sdiff, hB2, Finset.mem_filter, not_and] at htG
  obtain ⟨htT, htnb'⟩ := htG
  have htnb : ¬ ∃ i j, i < j ∧ Bd t i j := htnb' htT
  have hgood : ∀ i j, i ≠ j → ¬ Bd t i j := by
    intro i j hij hb
    rcases lt_or_gt_of_ne hij with h | h
    · exact htnb ⟨i, j, h, hb⟩
    · exact htnb ⟨j, i, h, hBdsymm t i j hb⟩
  refine ⟨t, ?_, (hmemT t).1 htT, ?_, hSt⟩
  · intro i j hij
    by_contra hne
    exact hgood i j hne (Or.inl hij)
  · intro i j hij hr
    exact hgood i j hij (Or.inr (Or.inl hr))

end ABCarmichael

theorem _root_.P2MRelease.sol_ABCarmichael_p186cq_selection  {ι : Type*} (k : ℕ) (hk : 1 ≤ k) (Qs : Finset ℕ) (rel : ℕ → ℕ → Prop)
    (hsymm : ∀ q ∈ Qs, ∀ q' ∈ Qs, rel q q' → rel q' q)
    (hdeg : ∀ q ∈ Qs, ∃ s : Finset ℕ, s.card ≤ 2 ∧ ∀ q' ∈ Qs, q' ≠ q → rel q q' → q' ∈ s)
    (Xs : Finset ι) (g : ι → ℕ → ℝ) (hg0 : ∀ x q, 0 ≤ g x q)
    (hmean : ∀ x ∈ Xs, ∑ q ∈ Qs, g x q ≤ 0.71 * Qs.card)
    (hn : 9 * (k : ℝ) ^ 2 ≤ 2 * Qs.card)
    (K : ℝ) (hK : (Xs.card : ℝ) ≤ K) :
    ∃ qs : Fin k → ℕ, Function.Injective qs ∧ (∀ j, qs j ∈ Qs) ∧
      (∀ i j, i ≠ j → ¬ rel (qs i) (qs j)) ∧
      ∑ x ∈ Xs, ∏ j, g x (qs j) ≤ 3 / 2 * K * (0.71 : ℝ) ^ k := ABCarmichael.p186_selection k hk Qs rel hsymm hdeg Xs g hg0 hmean hn K hK
