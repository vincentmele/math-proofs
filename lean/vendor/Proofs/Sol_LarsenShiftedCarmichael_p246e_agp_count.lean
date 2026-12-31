/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246e_agp_count`, Prove2Me theorem 7de9d008-6934-5ec7-bf4f-c18eed995706
  https://prove2.me/theorems/7de9d008-6934-5ec7-bf4f-c18eed995706
Submission 708880ae-cfd2-435f-ba79-e04b1d18e9d0 by vincentmele,
  submitted 2026-12-29 18:56 UTC, accepted 2026-12-29 18:57 UTC.
Statement by vincentmele, published 2026-12-29 18:55 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 18:57 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246e_agp_count`;
  4 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib

namespace P257E3

/-- A sub-lemma of the zero-sum hypothesis: every large enough subset `S` of the index set contains a
nonempty subset with product `1`. -/
private theorem sub_zero_sum {A : Type} [CommGroup A] (D : ℕ)
    (hzs : ∀ (n : ℕ), D ≤ n → ∀ s : Fin n → A, ∃ I : Finset (Fin n), I.Nonempty ∧ ∏ i ∈ I, s i = 1)
    {n : ℕ} (s : Fin n → A) (S : Finset (Fin n)) (hS : D ≤ S.card) :
    ∃ I : Finset (Fin n), I ⊆ S ∧ I.Nonempty ∧ ∏ i ∈ I, s i = 1 := by
  let e : Fin S.card ≃ S := S.equivFin.symm
  let emb : Fin S.card ↪ Fin n := ⟨fun i => (e i).1, fun a b h => e.injective (Subtype.ext h)⟩
  obtain ⟨I, hI, hprod⟩ := hzs S.card hS (fun i => s (emb i))
  refine ⟨I.map emb, ?_, hI.map, ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 hx
    exact (e i).2
  · rw [Finset.prod_map]
    exact hprod

/-- Greedy extraction: every subset `S` contains a subset `W` with product `1` such that fewer than `D`
elements of `S` are left over. -/
private theorem greedy {A : Type} [CommGroup A] (D : ℕ)
    (hzs : ∀ (n : ℕ), D ≤ n → ∀ s : Fin n → A, ∃ I : Finset (Fin n), I.Nonempty ∧ ∏ i ∈ I, s i = 1)
    {n : ℕ} (s : Fin n → A) :
    ∀ (m : ℕ) (S : Finset (Fin n)), S.card = m →
      ∃ W : Finset (Fin n), W ⊆ S ∧ ∏ i ∈ W, s i = 1 ∧ (S \ W).card < D := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro S hSm
    by_cases hlt : S.card < D
    · exact ⟨∅, Finset.empty_subset _, by simp, by simpa using hlt⟩
    · have hlt : D ≤ S.card := not_lt.1 hlt
      obtain ⟨I, hIS, hIne, hIprod⟩ := sub_zero_sum D hzs s S hlt
      have hcard : (S \ I).card < m := by
        rw [← hSm]
        apply Finset.card_lt_card
        exact Finset.sdiff_ssubset hIS hIne
      obtain ⟨W, hWS, hWprod, hWcard⟩ := ih _ hcard (S \ I) rfl
      refine ⟨I ∪ W, ?_, ?_, ?_⟩
      · exact Finset.union_subset hIS (hWS.trans Finset.sdiff_subset)
      · have hdisj : Disjoint I W := by
          rw [Finset.disjoint_left]
          intro x hxI hxW
          exact (Finset.mem_sdiff.1 (hWS hxW)).2 hxI
        rw [Finset.prod_union hdisj, hIprod, hWprod, one_mul]
      · have : S \ (I ∪ W) = (S \ I) \ W := by
          ext x; simp [Finset.mem_sdiff, Finset.mem_union]; tauto
        rw [this]; exact hWcard

open Classical in
private theorem count_main {A : Type} [CommGroup A] (D : ℕ)
    (hzs : ∀ (n : ℕ), D ≤ n → ∀ s : Fin n → A, ∃ I : Finset (Fin n), I.Nonempty ∧ ∏ i ∈ I, s i = 1)
    (n : ℕ) (hn : 2 * D ≤ n) (s : Fin n → A) :
    (2 : ℝ) ^ n / (n : ℝ) ^ (D + 1) ≤
      ((((Finset.univ : Finset (Fin n)).powerset.filter fun I => ∏ i ∈ I, s i = 1).card : ℕ) : ℝ) := by
  have hD1 : 1 ≤ D := by
    by_contra h
    have hD0 : D = 0 := by omega
    subst hD0
    obtain ⟨I, hI, _⟩ := hzs 0 le_rfl (fun i => i.elim0)
    obtain ⟨x, _⟩ := hI
    exact x.elim0
  set Z := (Finset.univ : Finset (Fin n)).powerset.filter fun I => ∏ i ∈ I, s i = 1 with hZ
  set t := n / 2 with ht
  have hn2 : 2 ≤ n := by omega
  -- the choice function
  have hex : ∀ S : Finset (Fin n), ∃ W : Finset (Fin n), W ⊆ S ∧ ∏ i ∈ W, s i = 1 ∧ (S \ W).card < D :=
    fun S => greedy D hzs s _ S rfl
  choose W hWS hWprod hWcard using hex
  set T : Finset (Finset (Fin n)) := Finset.powersetCard t Finset.univ with hT
  have hTcard : T.card = n.choose t := by simp [hT]
  have himg : T.image W ⊆ Z := by
    intro w hw
    obtain ⟨S, _, rfl⟩ := Finset.mem_image.1 hw
    simp [hZ, hWprod S]
  have hfib : ∀ a ∈ T.image W, (T.filter fun S => W S = a).card ≤ n ^ (D - 1) := by
    intro a ha
    obtain ⟨S₀, hS₀, rfl⟩ := Finset.mem_image.1 ha
    -- all S in the fibre are mapped injectively to subsets of `univ` of size `t - |W S₀|`
    have hk : ∀ S ∈ T.filter (fun S => W S = W S₀), (S \ W S₀).card = t - (W S₀).card := by
      intro S hS
      obtain ⟨hST, hSW⟩ := Finset.mem_filter.1 hS
      have hSc : S.card = t := by simpa [hT] using hST
      have := Finset.card_sdiff_of_subset (hWS S)
      rw [hSW] at this
      omega
    set k := t - (W S₀).card with hk_def
    have hkD : k < D := by
      have := hWcard S₀
      have h2 : (S₀ \ W S₀).card = k := by
        have hS₀c : S₀.card = t := by simpa [hT] using hS₀
        have := Finset.card_sdiff_of_subset (hWS S₀)
        omega
      omega
    have hinj : Set.InjOn (fun S => S \ W S₀) (T.filter fun S => W S = W S₀ : Finset _) := by
      intro S hS S' hS' h
      simp only at h
      obtain ⟨_, hSW⟩ := Finset.mem_filter.1 hS
      obtain ⟨_, hSW'⟩ := Finset.mem_filter.1 hS'
      have e1 : S = (S \ W S₀) ∪ W S₀ := by
        rw [Finset.sdiff_union_of_subset (by rw [← hSW]; exact hWS S)]
      have e2 : S' = (S' \ W S₀) ∪ W S₀ := by
        rw [Finset.sdiff_union_of_subset (by rw [← hSW']; exact hWS S')]
      rw [e1, e2, h]
    calc (T.filter fun S => W S = W S₀).card
        ≤ (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card := by
          apply Finset.card_le_card_of_injOn (fun S => S \ W S₀) _ hinj
          intro S hS
          simp only [Finset.mem_coe, Finset.mem_powersetCard]
          exact ⟨Finset.subset_univ _, hk S hS⟩
      _ = n.choose k := by simp
      _ ≤ n ^ k := by simpa using Nat.choose_le_pow n k
      _ ≤ n ^ (D - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : T.card ≤ n ^ (D - 1) * (T.image W).card :=
    Finset.card_le_mul_card_image T _ hfib
  have h2 : (T.image W).card ≤ Z.card := Finset.card_le_card himg
  -- 2^n ≤ (n+1) * C(n, n/2)
  have h3 : 2 ^ n ≤ (n + 1) * n.choose t := by
    have := Nat.sum_range_choose n
    rw [← this]
    calc ∑ i ∈ Finset.range (n + 1), n.choose i
        ≤ ∑ _i ∈ Finset.range (n + 1), n.choose t :=
          Finset.sum_le_sum fun i _ => Nat.choose_le_middle i n
      _ = (n + 1) * n.choose t := by simp
  have h4 : 2 ^ n ≤ n ^ (D + 1) * Z.card := by
    have hnn : n + 1 ≤ n ^ 2 := by nlinarith
    calc 2 ^ n ≤ (n + 1) * n.choose t := h3
      _ ≤ n ^ 2 * (n ^ (D - 1) * Z.card) := by
          apply Nat.mul_le_mul hnn
          calc n.choose t = T.card := hTcard.symm
            _ ≤ n ^ (D - 1) * (T.image W).card := h1
            _ ≤ n ^ (D - 1) * Z.card := Nat.mul_le_mul_left _ h2
      _ = n ^ (D + 1) * Z.card := by
          rw [← mul_assoc, ← pow_add]; congr 2; omega
  have hnpos : (0 : ℝ) < (n : ℝ) ^ (D + 1) := by
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    positivity
  rw [div_le_iff₀ hnpos]
  have : ((2 ^ n : ℕ) : ℝ) ≤ ((n ^ (D + 1) * Z.card : ℕ) : ℝ) := by exact_mod_cast h4
  push_cast at this
  linarith

open Classical in
private theorem solution_aux {A : Type} [CommGroup A] (D : ℕ)
    (hzs : ∀ (n : ℕ), D ≤ n → ∀ s : Fin n → A, ∃ I : Finset (Fin n), I.Nonempty ∧ ∏ i ∈ I, s i = 1) :
    ∀ (n : ℕ), 2 * D ≤ n → ∀ s : Fin n → A,
      (2 : ℝ) ^ n / (n : ℝ) ^ (D + 1) ≤
        ((((Finset.univ : Finset (Fin n)).powerset.filter fun I => ∏ i ∈ I, s i = 1).card : ℕ) : ℝ) :=
  fun n hn s => count_main D hzs n hn s

end P257E3

open Classical in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246e_agp_count {A : Type} [CommGroup A] (D : ℕ)
    (hzs : ∀ (n : ℕ), D ≤ n → ∀ s : Fin n → A, ∃ I : Finset (Fin n), I.Nonempty ∧ ∏ i ∈ I, s i = 1) :
    ∀ (n : ℕ), 2 * D ≤ n → ∀ s : Fin n → A,
      (2 : ℝ) ^ n / (n : ℝ) ^ (D + 1) ≤
        ((((Finset.univ : Finset (Fin n)).powerset.filter fun I => ∏ i ∈ I, s i = 1).card : ℕ) : ℝ) :=
  P257E3.solution_aux D hzs
