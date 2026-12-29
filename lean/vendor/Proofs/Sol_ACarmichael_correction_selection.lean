/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ACarmichael.correction_selection`, Prove2Me theorem e3ec2f8a-6273-5ca2-8443-9ac3a44750f0
  https://prove2.me/theorems/e3ec2f8a-6273-5ca2-8443-9ac3a44750f0
Submission fdb8d09e-7bf7-416b-874e-613194410545 by vincentmele,
  submitted 2026-12-22 16:01 UTC, accepted 2026-12-22 16:02 UTC.
Statement by vincentmele, published 2026-12-22 15:43 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-22 16:02 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ACarmichael_correction_selection`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
open Real Filter
open scoped Topology

theorem _root_.P2MRelease.sol_ACarmichael_correction_selection (A : Finset ℕ) (hA : 0 < A.card) (𝒳 : Finset (ℕ → ℂ)) (s : ℤ)
    (c : ℝ) (k : ℕ)
    (hc : ∀ f ∈ 𝒳, ∑ q ∈ A, ‖(1 + f q) / 2‖ ^ 2 ≤ c * A.card)
    (hk : 8 * (𝒳.card : ℝ) * Real.sqrt c ^ k + 2 * (k : ℝ) ^ 2 / A.card < 1) :
    ∃ Q : Finset ℕ, Q ⊆ A ∧ Q.card = k ∧
      (∀ q ∈ Q, ∀ q' ∈ Q, q ≠ q' → (q : ℤ) ≠ q' + s) ∧
      ∑ f ∈ 𝒳, ∏ q ∈ Q, ‖(1 + f q) / 2‖ < 1 / 8 := by
  classical
  set n : ℕ := A.card with hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hA
  set T : Finset (Fin k → ℕ) := Fintype.piFinset (fun _ : Fin k => A) with hT
  have hTcard : T.card = n ^ k := by simp [hT, Fintype.card_piFinset, hn]
  have hmemT : ∀ t, t ∈ T ↔ ∀ i, t i ∈ A := fun t => by simp [hT, Fintype.mem_piFinset]
  set S : (Fin k → ℕ) → ℝ := fun t => ∑ f ∈ 𝒳, ∏ i, ‖(1 + f (t i)) / 2‖ with hS
  have hS0 : ∀ t, 0 ≤ S t := fun t =>
    Finset.sum_nonneg (fun f _ => Finset.prod_nonneg (fun i _ => norm_nonneg _))
  -- total average of S
  have hsum : ∑ t ∈ T, S t ≤ 𝒳.card * (n : ℝ) ^ k * Real.sqrt c ^ k := by
    have e : ∑ t ∈ T, S t = ∑ f ∈ 𝒳, (∑ q ∈ A, ‖(1 + f q) / 2‖) ^ k := by
      simp only [hS]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun f _ => ?_)
      rw [← Fin.prod_const k (∑ q ∈ A, ‖(1 + f q) / 2‖)]
      exact (Finset.prod_univ_sum (fun _ : Fin k => A) (fun _ q => ‖(1 + f q) / 2‖)).symm
    rw [e]
    calc ∑ f ∈ 𝒳, (∑ q ∈ A, ‖(1 + f q) / 2‖) ^ k
        ≤ ∑ f ∈ 𝒳, (n : ℝ) ^ k * Real.sqrt c ^ k := by
          refine Finset.sum_le_sum (fun f hf => ?_)
          have h1 := hc f hf
          have hc0 : 0 ≤ c := by
            have : 0 ≤ ∑ q ∈ A, ‖(1 + f q) / 2‖ ^ 2 :=
              Finset.sum_nonneg (fun q _ => by positivity)
            by_contra hneg
            push_neg at hneg
            nlinarith
          have h2 : (∑ q ∈ A, ‖(1 + f q) / 2‖) ^ 2 ≤ ((n : ℝ) * Real.sqrt c) ^ 2 := by
            calc (∑ q ∈ A, ‖(1 + f q) / 2‖) ^ 2 ≤ (A.card : ℝ) * ∑ q ∈ A, ‖(1 + f q) / 2‖ ^ 2 :=
                  sq_sum_le_card_mul_sum_sq
              _ ≤ (n : ℝ) * (c * n) := by gcongr
              _ = ((n : ℝ) * Real.sqrt c) ^ 2 := by
                  rw [mul_pow, Real.sq_sqrt hc0]; ring
          have h3 : (∑ q ∈ A, ‖(1 + f q) / 2‖) ≤ (n : ℝ) * Real.sqrt c :=
            (pow_le_pow_iff_left₀ (Finset.sum_nonneg (fun q _ => norm_nonneg _))
              (by positivity) (by norm_num)).mp h2
          calc (∑ q ∈ A, ‖(1 + f q) / 2‖) ^ k ≤ ((n : ℝ) * Real.sqrt c) ^ k :=
                pow_le_pow_left₀ (Finset.sum_nonneg (fun q _ => norm_nonneg _)) h3 k
            _ = _ := mul_pow _ _ _
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  -- Markov
  set B1 : Finset (Fin k → ℕ) := T.filter (fun t => 1 / 8 ≤ S t) with hB1
  have hB1card : (B1.card : ℝ) ≤ 8 * (𝒳.card * (n : ℝ) ^ k * Real.sqrt c ^ k) := by
    have h := Finset.card_nsmul_le_sum B1 S (1 / 8) (fun t ht => (Finset.mem_filter.mp ht).2)
    have h' : ∑ t ∈ B1, S t ≤ ∑ t ∈ T, S t :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun t _ _ => hS0 t)
    rw [nsmul_eq_mul] at h
    linarith
  -- pair counting
  have hpair : ∀ i j : Fin k, i ≠ j → ∀ φ : ℕ → ℤ,
      (T.filter (fun t => (t i : ℤ) = φ (t j))).card ≤ n ^ (k - 1) := by
    intro i j hij φ
    have hcardU : (Fintype.piFinset (fun _ : {l : Fin k // l ≠ i} => A)).card = n ^ (k - 1) := by
      simp [Fintype.card_piFinset, Fintype.card_subtype_compl, hn]
    rw [← hcardU]
    refine Finset.card_le_card_of_injOn (fun t => fun l : {l : Fin k // l ≠ i} => t l.1) ?_ ?_
    · intro t ht
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at ht
      simp only [Finset.mem_coe, Fintype.mem_piFinset]
      intro l
      exact (hmemT t).mp ht.1 _
    · intro t ht t' ht' htt
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at ht ht'
      have hj : t j = t' j := congrFun htt ⟨j, hij.symm⟩
      funext l
      by_cases hl : l = i
      · subst hl
        have : (t l : ℤ) = t' l := by rw [ht.2, ht'.2, hj]
        exact_mod_cast this
      · exact congrFun htt ⟨l, hl⟩
  set Bd : (Fin k → ℕ) → Fin k → Fin k → Prop :=
    fun t i j => (t i : ℤ) = t j ∨ (t i : ℤ) = t j + s with hBd
  have hpair2 : ∀ i j : Fin k, i ≠ j →
      ((T.filter (fun t => Bd t i j)).card : ℝ) * n ≤ 2 * (n : ℝ) ^ k := by
    intro i j hij
    have hk0 : 0 < k := Fin.pos i
    have hsub : T.filter (fun t => Bd t i j) ⊆
        T.filter (fun t => (t i : ℤ) = (fun q : ℕ => (q : ℤ)) (t j)) ∪
        T.filter (fun t => (t i : ℤ) = (fun q : ℕ => (q : ℤ) + s) (t j)) := by
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_union, hBd] at ht ⊢
      rcases ht.2 with h | h
      · exact Or.inl ⟨ht.1, h⟩
      · exact Or.inr ⟨ht.1, h⟩
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 : (T.filter (fun t => (t i : ℤ) = (t j : ℤ))).card ≤ n ^ (k - 1) :=
      hpair i j hij (fun q : ℕ => (q : ℤ))
    have h3 : (T.filter (fun t => (t i : ℤ) = (t j : ℤ) + s)).card ≤ n ^ (k - 1) :=
      hpair i j hij (fun q : ℕ => (q : ℤ) + s)
    have h4 : (T.filter (fun t => Bd t i j)).card ≤ 2 * n ^ (k - 1) :=
      h1.trans ((add_le_add h2 h3).trans (le_of_eq (two_mul _).symm))
    have h5 : n ^ (k - 1) * n = n ^ k := by
      rw [← pow_succ]; congr 1; omega
    have h6 : ((T.filter (fun t => Bd t i j)).card : ℝ) ≤ 2 * (n : ℝ) ^ (k - 1) := by
      exact_mod_cast h4
    have h7 : ((n : ℝ) ^ (k - 1)) * n = (n : ℝ) ^ k := by exact_mod_cast h5
    calc _ ≤ 2 * (n : ℝ) ^ (k - 1) * n := by gcongr
      _ = _ := by rw [mul_assoc, h7]
  set B2 : Finset (Fin k → ℕ) := T.filter (fun t => ∃ i j, i ≠ j ∧ Bd t i j) with hB2
  have hB2sub : B2 ⊆ (Finset.univ.offDiag : Finset (Fin k × Fin k)).biUnion
      (fun p => T.filter (fun t => Bd t p.1 p.2)) := by
    intro t ht
    simp only [hB2, Finset.mem_filter] at ht
    obtain ⟨htT, i, j, hij, hb⟩ := ht
    simp only [Finset.mem_biUnion, Finset.mem_offDiag, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨(i, j), hij, htT, hb⟩
  have hB2card : (B2.card : ℝ) * n ≤ 2 * (k : ℝ) ^ 2 * (n : ℝ) ^ k := by
    have h1 : B2.card ≤ ∑ p ∈ (Finset.univ.offDiag : Finset (Fin k × Fin k)),
        (T.filter (fun t => Bd t p.1 p.2)).card :=
      (Finset.card_le_card hB2sub).trans Finset.card_biUnion_le
    have h2 : (B2.card : ℝ) ≤ ∑ p ∈ (Finset.univ.offDiag : Finset (Fin k × Fin k)),
        ((T.filter (fun t => Bd t p.1 p.2)).card : ℝ) := by exact_mod_cast h1
    have h3 : (B2.card : ℝ) * n ≤ ∑ p ∈ (Finset.univ.offDiag : Finset (Fin k × Fin k)),
        ((T.filter (fun t => Bd t p.1 p.2)).card : ℝ) * n := by
      rw [← Finset.sum_mul]; gcongr
    refine h3.trans ?_
    calc _ ≤ ∑ p ∈ (Finset.univ.offDiag : Finset (Fin k × Fin k)), 2 * (n : ℝ) ^ k :=
          Finset.sum_le_sum (fun p hp => hpair2 p.1 p.2 (Finset.mem_offDiag.mp hp).2.2)
      _ = ((Finset.univ.offDiag : Finset (Fin k × Fin k)).card : ℝ) * (2 * (n : ℝ) ^ k) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k : ℝ) ^ 2 * (2 * (n : ℝ) ^ k) := by
          gcongr
          have : (Finset.univ.offDiag : Finset (Fin k × Fin k)).card ≤ k ^ 2 := by
            rw [Finset.offDiag_card]; simp [pow_two]
          exact_mod_cast this
      _ = _ := by ring
  -- existence of a good tuple
  have hlt : B1.card + B2.card < T.card := by
    have hT' : (T.card : ℝ) = (n : ℝ) ^ k := by rw [hTcard]; push_cast; rfl
    have hB2' : (B2.card : ℝ) ≤ 2 * (k : ℝ) ^ 2 / n * (n : ℝ) ^ k := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hnR]; exact hB2card
    have : ((B1.card + B2.card : ℕ) : ℝ) < T.card := by
      push_cast
      rw [hT']
      have hnk : (0 : ℝ) < (n : ℝ) ^ k := by positivity
      have := mul_lt_mul_of_pos_right hk hnk
      nlinarith
    exact_mod_cast this
  have hex : ∃ t ∈ T, t ∉ B1 ∧ t ∉ B2 := by
    by_contra hcon
    push_neg at hcon
    have : T ⊆ B1 ∪ B2 := by
      intro t ht
      by_cases h1 : t ∈ B1
      · exact Finset.mem_union_left _ h1
      · exact Finset.mem_union_right _ (hcon t ht h1)
    have := (Finset.card_le_card this).trans (Finset.card_union_le _ _)
    omega
  obtain ⟨t, htT, htB1, htB2⟩ := hex
  have hSt : S t < 1 / 8 := by
    by_contra h
    push_neg at h
    exact htB1 (Finset.mem_filter.mpr ⟨htT, h⟩)
  have hgood : ∀ i j, i ≠ j → ¬ Bd t i j := by
    intro i j hij hb
    exact htB2 (Finset.mem_filter.mpr ⟨htT, i, j, hij, hb⟩)
  have hinj : Function.Injective t := by
    intro i j hij
    by_contra hne
    exact hgood i j hne (Or.inl (by exact_mod_cast hij))
  refine ⟨Finset.univ.image t, ?_, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
    exact (hmemT t).mp htT i
  · rw [Finset.card_image_of_injective _ hinj]; simp
  · intro q hq q' hq' hqq'
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq'
    have hij : i ≠ j := fun h => hqq' (by rw [h])
    intro h
    exact hgood i j hij (Or.inr h)
  · have : ∀ f : ℕ → ℂ, ∏ q ∈ Finset.univ.image t, ‖(1 + f q) / 2‖ = ∏ i, ‖(1 + f (t i)) / 2‖ :=
      fun f => Finset.prod_image (fun i _ j _ h => hinj h)
    simp only [this]
    exact hSt
