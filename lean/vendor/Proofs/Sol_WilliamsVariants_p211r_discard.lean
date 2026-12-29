/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `WilliamsVariants.p211r_discard`, Prove2Me theorem 18ffb889-74ad-5c87-b80b-8adcca6ff46f
  https://prove2.me/theorems/18ffb889-74ad-5c87-b80b-8adcca6ff46f
Submission 18108326-57a6-4534-9640-590ab30c92bd by vincentmele,
  submitted 2026-12-24 18:51 UTC, accepted 2026-12-24 18:54 UTC.
Statement by vincentmele, published 2026-12-24 18:48 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-24 18:54 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_WilliamsVariants_p211r_discard`;
  30 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
-- Clean-room: written from the paper's mathematics only; the author's Lean (autoresearch@c4f129171efb) was not read.
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ShuniaAssembly
import Definitions.Def_WilliamsVariants
import Theorems.Thm_ShuniaWilliams_discard_lemma

namespace P211r

open ShuniaWilliams

variable {C X : ℝ}

/-- Labels of the free pool primes and of the V-products of all pairs. -/
private abbrev LItem := ℕ ⊕ (ℕ × (Finset ℕ × Finset ℕ))

/-- The finite set of labels used in the discard step. -/
private def itemFinset (d : AssemblyData C X) (H : Finset ℕ) : Finset LItem :=
  H.image (fun f => (Sum.inl f : LItem)) ∪
    (Finset.range d.corr.length).biUnion
      (fun j => (d.pairs j).image (fun uv => (Sum.inr (j, uv) : LItem)))

private noncomputable def itemList (d : AssemblyData C X) (H : Finset ℕ) : List LItem :=
  (itemFinset d H).toList

private def itemValid (d : AssemblyData C X) (H : Finset ℕ) : LItem → Prop
  | Sum.inl f => f ∈ H
  | Sum.inr p => p.1 < d.corr.length ∧ p.2 ∈ d.pairs p.1

private lemma mem_itemFinset_iff (d : AssemblyData C X) (H : Finset ℕ) (it : LItem) :
    it ∈ itemFinset d H ↔
      (match it with
       | Sum.inl f => f ∈ H
       | Sum.inr p => p.1 < d.corr.length ∧ p.2 ∈ d.pairs p.1) := by
  rcases it with f | ⟨j, uv⟩
  · simp [itemFinset]
  · simp [itemFinset, Finset.mem_biUnion, Finset.mem_range]

private lemma itemValid_of_mem_itemList (d : AssemblyData C X) {H : Finset ℕ} {it : LItem}
    (hit : it ∈ itemList d H) : itemValid d H it := by
  rw [itemList, Finset.mem_toList] at hit
  exact (mem_itemFinset_iff d H it).1 hit

private def itemVPrimes : LItem → Finset ℕ
  | Sum.inl f => {f}
  | Sum.inr p => p.2.2

private def itemVProduct (it : LItem) : ℕ := ∏ r ∈ itemVPrimes it, r

private lemma mem_blockPrimes_of_mem_pairs (d : AssemblyData C X) {j : ℕ} {uv : Finset ℕ × Finset ℕ}
    {r : ℕ} (hj : j < d.corr.length) (huv : uv ∈ d.pairs j) (hr : r ∈ uv.1 ∪ uv.2) :
    r ∈ blockPrimes d.pairs d.corr.length := by
  unfold blockPrimes rowPrimes
  refine Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hj, ?_⟩
  exact Finset.mem_biUnion.2 ⟨uv, huv, hr⟩

private noncomputable def unitPool (d : AssemblyData C X) (f : ℕ) : (ZMod (d.p₀ ^ 2 - 1))ˣ :=
  if h : f ∈ d.pool then
    ZMod.unitOfCoprime f (d.coprime_M f (by simp [h]))
  else 1

private noncomputable def unitBlock (d : AssemblyData C X) (r : ℕ) : (ZMod (d.p₀ ^ 2 - 1))ˣ :=
  if h : r ∈ blockPrimes d.pairs d.corr.length then
    ZMod.unitOfCoprime r (d.coprime_M r (by simp [h]))
  else 1

private lemma unitPool_coe (d : AssemblyData C X) {f : ℕ} (hf : f ∈ d.pool) :
    ((unitPool d f : (ZMod (d.p₀ ^ 2 - 1))ˣ) : ZMod (d.p₀ ^ 2 - 1)) = (f : ZMod (d.p₀ ^ 2 - 1)) := by
  unfold unitPool
  rw [dif_pos hf, ZMod.coe_unitOfCoprime]

private lemma unitBlock_coe (d : AssemblyData C X) {r : ℕ} (hr : r ∈ blockPrimes d.pairs d.corr.length) :
    ((unitBlock d r : (ZMod (d.p₀ ^ 2 - 1))ˣ) : ZMod (d.p₀ ^ 2 - 1)) = (r : ZMod (d.p₀ ^ 2 - 1)) := by
  unfold unitBlock
  rw [dif_pos hr, ZMod.coe_unitOfCoprime]

private noncomputable def labelPair (d : AssemblyData C X) (uv : Finset ℕ × Finset ℕ) :
    (ZMod (d.p₀ ^ 2 - 1))ˣ :=
  ∏ r ∈ uv.2, unitBlock d r

private lemma labelPair_coe (d : AssemblyData C X) {uv : Finset ℕ × Finset ℕ}
    (hb : ∀ r ∈ uv.2, r ∈ blockPrimes d.pairs d.corr.length) :
    ((labelPair d uv : (ZMod (d.p₀ ^ 2 - 1))ˣ) : ZMod (d.p₀ ^ 2 - 1)) =
      ∏ r ∈ uv.2, (r : ZMod (d.p₀ ^ 2 - 1)) := by
  unfold labelPair
  rw [Units.coe_prod]
  apply Finset.prod_congr rfl
  intro r hr
  exact unitBlock_coe d (hb r hr)

private noncomputable def labelOfItem (d : AssemblyData C X) (H : Finset ℕ) : LItem → (ZMod (d.p₀ ^ 2 - 1))ˣ
  | Sum.inl f => if h : f ∈ H then unitPool d f else 1
  | Sum.inr p => labelPair d p.2

private lemma labelOfItem_coe (d : AssemblyData C X) {H : Finset ℕ} (hH : H ⊆ d.pool) {it : LItem}
    (hit : it ∈ itemList d H) :
    ((labelOfItem d H it : (ZMod (d.p₀ ^ 2 - 1))ˣ) : ZMod (d.p₀ ^ 2 - 1)) =
      ((itemVProduct it : ℕ) : ZMod (d.p₀ ^ 2 - 1)) := by
  have hv := itemValid_of_mem_itemList d hit
  cases it with
  | inl f =>
    simp only [itemValid] at hv
    simp only [labelOfItem, dif_pos hv, unitPool_coe d (hH hv)]
    simp [itemVProduct, itemVPrimes]
  | inr p =>
    rcases p with ⟨j, uv⟩
    simp only [itemValid] at hv
    simp only [labelOfItem, labelPair_coe d (fun r hr =>
      mem_blockPrimes_of_mem_pairs d hv.1 hv.2 (Finset.mem_union_right _ hr))]
    simp [itemVProduct, itemVPrimes, Nat.cast_prod]

private def retainedFree (l₀ : List LItem) : Finset ℕ :=
  (l₀.filterMap (fun it => match it with
    | Sum.inl f => some f
    | Sum.inr _ => none)).toFinset

private def retainedPairs (l₀ : List LItem) (j : ℕ) : Finset (Finset ℕ × Finset ℕ) :=
  (l₀.filterMap (fun it => match it with
    | Sum.inr p => if p.1 = j then some p.2 else none
    | Sum.inl _ => none)).toFinset

private lemma mem_retainedFree {l₀ : List LItem} {f : ℕ} :
    f ∈ retainedFree l₀ ↔ (Sum.inl f : LItem) ∈ l₀ := by
  rw [retainedFree, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨it, hit, hsome⟩
    cases it with
    | inl g =>
      simp only [Option.some.injEq] at hsome
      subst hsome
      exact hit
    | inr p => simp at hsome
  · intro h
    exact ⟨Sum.inl f, h, rfl⟩

private lemma mem_retainedPairs {l₀ : List LItem} {j : ℕ} {uv : Finset ℕ × Finset ℕ} :
    uv ∈ retainedPairs l₀ j ↔ (Sum.inr (j, uv) : LItem) ∈ l₀ := by
  rw [retainedPairs, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨it, hit, hsome⟩
    cases it with
    | inl f => simp at hsome
    | inr p =>
      rcases p with ⟨j', uv'⟩
      by_cases h : j' = j
      · have hsome' : uv' = uv := by simpa [h] using hsome
        subst hsome'
        subst h
        exact hit
      · simp [h] at hsome
  · intro h
    exact ⟨Sum.inr (j, uv), h, by simp⟩

private lemma retainedFree_subset_H (d : AssemblyData C X) {H : Finset ℕ} {l₀ : List LItem}
    (hl₀ : l₀.Sublist (itemList d H)) : retainedFree l₀ ⊆ H := by
  intro f hf
  rw [mem_retainedFree] at hf
  have hv := itemValid_of_mem_itemList d (hl₀.subset hf)
  simpa [itemValid] using hv

private lemma retainedFree_subset_pool (d : AssemblyData C X) {H : Finset ℕ} {l₀ : List LItem}
    (hH : H ⊆ d.pool) (hl₀ : l₀.Sublist (itemList d H)) :
    retainedFree l₀ ⊆ d.pool :=
  fun f hf => hH (retainedFree_subset_H d hl₀ hf)

private lemma retainedPairs_subset_pairs (d : AssemblyData C X) {H : Finset ℕ} {l₀ : List LItem}
    (hl₀ : l₀.Sublist (itemList d H)) (j : ℕ) :
    retainedPairs l₀ j ⊆ d.pairs j := by
  intro uv huv
  rw [mem_retainedPairs] at huv
  have hv := itemValid_of_mem_itemList d (hl₀.subset huv)
  simpa [itemValid] using hv.2

private lemma itemFinset_discard_partition (d : AssemblyData C X) {H : Finset ℕ} {l₀ : List LItem}
    (hl₀ : l₀.Sublist (itemList d H)) :
    l₀.toFinset =
      (retainedFree l₀).image (fun f => (Sum.inl f : LItem)) ∪
      (Finset.range d.corr.length).biUnion
        (fun j => (retainedPairs l₀ j).image (fun uv => (Sum.inr (j, uv) : LItem))) := by
  ext it
  rw [List.mem_toFinset]
  constructor
  · intro hit
    have hitall : it ∈ itemList d H := hl₀.subset hit
    have hv := itemValid_of_mem_itemList d hitall
    cases it with
    | inl f =>
      apply Finset.mem_union_left
      exact Finset.mem_image.2 ⟨f, by rw [mem_retainedFree]; exact hit, rfl⟩
    | inr p =>
      rcases p with ⟨j, uv⟩
      simp only [itemValid] at hv
      apply Finset.mem_union_right
      refine Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hv.1, ?_⟩
      exact Finset.mem_image.2 ⟨uv, by rw [mem_retainedPairs]; exact hit, rfl⟩
  · intro h
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_range] at h
    rcases h with ⟨f, hf, rfl⟩ | ⟨j, hj, uv, huv, rfl⟩
    · rw [mem_retainedFree] at hf
      exact hf
    · rw [mem_retainedPairs] at huv
      exact huv

private lemma prod_itemFinset_eq (d : AssemblyData C X) {H : Finset ℕ} {l₀ : List LItem}
    (hl₀ : l₀.Sublist (itemList d H)) :
    ∏ it ∈ l₀.toFinset, itemVProduct it =
      (∏ f ∈ retainedFree l₀, f) *
      (∏ j ∈ Finset.range d.corr.length,
        ∏ uv ∈ retainedPairs l₀ j, ∏ r ∈ uv.2, r) := by
  rw [itemFinset_discard_partition d hl₀]
  have hdisjAB : Disjoint ((retainedFree l₀).image (fun f => (Sum.inl f : LItem)))
      ((Finset.range d.corr.length).biUnion
        (fun j => (retainedPairs l₀ j).image (fun uv => (Sum.inr (j, uv) : LItem)))) := by
    rw [Finset.disjoint_left]
    intro it h1 h2
    rw [Finset.mem_image] at h1
    rcases h1 with ⟨f, _, rfl⟩
    simp only [Finset.mem_biUnion, Finset.mem_image] at h2
    rcases h2 with ⟨j, hj, uv, huv, hEq⟩
    simp at hEq
  rw [Finset.prod_union hdisjAB]
  congr 1
  · rw [Finset.prod_image]
    · apply Finset.prod_congr rfl
      intro f hf
      simp [itemVProduct, itemVPrimes]
    · intro f _ g _ h
      simpa using h
  · rw [Finset.prod_biUnion]
    · apply Finset.prod_congr rfl
      intro j hj
      rw [Finset.prod_image]
      · apply Finset.prod_congr rfl
        intro uv huv
        simp [itemVProduct, itemVPrimes]
      · intro uv _ uv' _ h
        simp at h
        exact h
    · intro j hj j' hj' hne
      change Disjoint (Finset.image (fun uv => (Sum.inr (j, uv) : LItem)) (retainedPairs l₀ j))
        (Finset.image (fun uv => (Sum.inr (j', uv) : LItem)) (retainedPairs l₀ j'))
      rw [Finset.disjoint_left]
      intro it h1 h2
      simp only [Finset.mem_image] at h1 h2
      rcases h1 with ⟨uv, _, rfl⟩
      rcases h2 with ⟨uv', _, hEq⟩
      simp only [Sum.inr.injEq, Prod.mk.injEq] at hEq
      exact hne hEq.1.symm

private def retainedVProduct (l₀ : List LItem) : ℕ :=
  ∏ it ∈ l₀.toFinset, itemVProduct it

private lemma discarded_card_lt_index (d : AssemblyData C X) {H : Finset ℕ} {l₀ : List LItem}
    (hl₀ : l₀.Sublist (itemList d H))
    (hlen : (itemList d H).length < l₀.length + d.D.index) :
    (itemFinset d H \ l₀.toFinset).card < d.D.index := by
  have hsub : l₀.toFinset ⊆ itemFinset d H := by
    intro it hit
    rw [List.mem_toFinset] at hit
    have hitlist : it ∈ itemList d H := hl₀.subset hit
    simpa [itemList] using hitlist
  have hcard : (itemFinset d H \ l₀.toFinset).card =
      (itemFinset d H).card - l₀.toFinset.card := Finset.card_sdiff_of_subset hsub
  have hcardItem : (itemFinset d H).card = (itemList d H).length := by
    simp [itemList, Finset.length_toList]
  have hcardL0 : l₀.toFinset.card = l₀.length :=
    List.toFinset_card_of_nodup (hl₀.nodup (Finset.nodup_toList _))
  have hlenle : l₀.length ≤ (itemList d H).length := hl₀.length_le
  rw [hcard, hcardItem, hcardL0]
  omega

private lemma card_pair_discard_le (d : AssemblyData C X) {H : Finset ℕ} {l₀ : List LItem}
    (hl₀ : l₀.Sublist (itemList d H)) {k : ℕ} (hk : k < d.corr.length) :
    (d.pairs k \ retainedPairs l₀ k).card ≤
      (itemFinset d H \ l₀.toFinset).card := by
  refine Finset.card_le_card_of_injOn
    (fun uv : Finset ℕ × Finset ℕ => (Sum.inr (k, uv) : LItem)) ?_ ?_
  · intro uv huv
    rw [Finset.mem_coe, Finset.mem_sdiff] at huv
    rw [Finset.mem_coe, Finset.mem_sdiff]
    constructor
    · have hmemF : (Sum.inr (k, uv) : LItem) ∈ itemFinset d H := by
        simp [itemFinset, Finset.mem_biUnion, Finset.mem_range, huv.1, hk]
      simpa [itemList] using hmemF
    · intro hmem
      rw [List.mem_toFinset] at hmem
      exact huv.2 ((mem_retainedPairs).2 hmem)
  · intro uv1 _ uv2 _ heq
    simpa using heq

private lemma card_free_discard_le (d : AssemblyData C X) {H : Finset ℕ} {l₀ : List LItem}
    (hl₀ : l₀.Sublist (itemList d H)) :
    (H \ retainedFree l₀).card ≤ (itemFinset d H \ l₀.toFinset).card := by
  refine Finset.card_le_card_of_injOn (fun f : ℕ => (Sum.inl f : LItem)) ?_ ?_
  · intro f hf
    rw [Finset.mem_coe, Finset.mem_sdiff] at hf ⊢
    constructor
    · simp [itemFinset, hf.1]
    · intro hmem
      rw [List.mem_toFinset] at hmem
      exact hf.2 ((mem_retainedFree).2 hmem)
  · intro a _ b _ heq
    simpa using heq

end P211r

open ShuniaWilliams P211r in
theorem _root_.P2MRelease.sol_WilliamsVariants_p211r_discard {C X : ℝ} (d : AssemblyData C X) (H : Finset ℕ) (hH : H ⊆ d.pool) :
    ∃ (Rfree : Finset ℕ) (R : ℕ → Finset (Finset ℕ × Finset ℕ)) (Tcorr : Finset ℕ),
      Rfree ⊆ H ∧ (∀ j < d.corr.length, R j ⊆ d.pairs j) ∧ Tcorr ⊆ d.corr.toFinset ∧
      ((H \ Rfree).card : ℝ) < X ^ (0.6 : ℝ) ∧
      (∀ j < d.corr.length, ((d.pairs j \ R j).card : ℝ) < X ^ (0.6 : ℝ)) ∧
      (∏ r ∈ Tcorr, (r : ZMod (d.p₀ ^ 2 - 1))) * (∏ f ∈ Rfree, (f : ZMod (d.p₀ ^ 2 - 1))) *
        ∏ j ∈ Finset.range d.corr.length, ∏ uv ∈ R j, ∏ r ∈ uv.2, (r : ZMod (d.p₀ ^ 2 - 1)) = 1 := by
  classical
  have hHsub := hH
  let lLab : List (ZMod (d.p₀ ^ 2 - 1))ˣ :=
    (itemList d H).map (labelOfItem d H)
  obtain ⟨l', hl'sub, hlen_lab, hprodD⟩ := discard_lemma d.D lLab
  have hl'sub' : l'.Sublist (List.map (labelOfItem d H) (itemList d H)) := by
    simpa [lLab] using hl'sub
  obtain ⟨l₀, hl₀sub, hl'eq⟩ := List.sublist_map_iff.mp hl'sub'
  have hlablen : (itemList d H).length < l₀.length + d.D.index := by
    have h := hlen_lab
    have hlen_map : l'.length = l₀.length := by
      rw [hl'eq]
      simp
    dsimp [lLab] at h
    rw [List.length_map] at h
    rwa [hlen_map] at h
  have hl₀nodup : l₀.Nodup := hl₀sub.nodup (Finset.nodup_toList _)
  have hval_l' : ((l'.prod : (ZMod (d.p₀ ^ 2 - 1))ˣ) : ZMod (d.p₀ ^ 2 - 1)) =
      (retainedVProduct l₀ : ZMod (d.p₀ ^ 2 - 1)) := by
    rw [hl'eq]
    rw [← List.prod_toFinset (labelOfItem d H) hl₀nodup]
    rw [Units.coe_prod]
    have hterm : ∀ it ∈ l₀.toFinset,
        ((labelOfItem d H it : (ZMod (d.p₀ ^ 2 - 1))ˣ) : ZMod (d.p₀ ^ 2 - 1)) =
          (itemVProduct it : ZMod (d.p₀ ^ 2 - 1)) := by
      intro it hit
      exact labelOfItem_coe d hHsub (hl₀sub.subset (List.mem_toFinset.mp hit))
    rw [Finset.prod_congr rfl hterm]
    rw [← Nat.cast_prod]
    rfl
  obtain ⟨Tcorr, hTcorr_sub, hTcorr_eq⟩ :=
    d.corr_covers (l'.prod)⁻¹ (d.D.inv_mem hprodD)
  have hprod_cond : (∏ r ∈ Tcorr, (r : ZMod (d.p₀ ^ 2 - 1))) *
      (retainedVProduct l₀ : ZMod (d.p₀ ^ 2 - 1)) = 1 := by
    rw [hTcorr_eq, ← hval_l']
    have hinv : (l'.prod)⁻¹ * l'.prod = 1 := inv_mul_cancel _
    have hcast := congrArg
      (fun u : (ZMod (d.p₀ ^ 2 - 1))ˣ => (u : ZMod (d.p₀ ^ 2 - 1))) hinv
    simpa using hcast
  have hdisc : (((itemFinset d H \ l₀.toFinset).card : ℕ) : ℝ) < X ^ (0.6 : ℝ) := by
    have h1 : (((itemFinset d H \ l₀.toFinset).card : ℕ) : ℝ) < (d.D.index : ℝ) := by
      exact_mod_cast discarded_card_lt_index d hl₀sub hlablen
    exact lt_of_lt_of_le h1 d.index_le
  refine ⟨retainedFree l₀, retainedPairs l₀, Tcorr, retainedFree_subset_H d hl₀sub,
    fun j _ => retainedPairs_subset_pairs d hl₀sub j, hTcorr_sub, ?_, ?_, ?_⟩
  · have hle : (H \ retainedFree l₀).card ≤ (itemFinset d H \ l₀.toFinset).card :=
      card_free_discard_le d hl₀sub
    have hle' : ((H \ retainedFree l₀).card : ℝ) ≤
        (((itemFinset d H \ l₀.toFinset).card : ℕ) : ℝ) := by exact_mod_cast hle
    exact lt_of_le_of_lt hle' hdisc
  · intro j hj
    have hle : (d.pairs j \ retainedPairs l₀ j).card ≤ (itemFinset d H \ l₀.toFinset).card :=
      card_pair_discard_le d hl₀sub hj
    have hle' : ((d.pairs j \ retainedPairs l₀ j).card : ℝ) ≤
        (((itemFinset d H \ l₀.toFinset).card : ℕ) : ℝ) := by exact_mod_cast hle
    exact lt_of_le_of_lt hle' hdisc
  · have hpart := prod_itemFinset_eq d hl₀sub
    unfold retainedVProduct at hprod_cond
    rw [hpart] at hprod_cond
    push_cast at hprod_cond
    rw [mul_assoc]
    exact hprod_cond
